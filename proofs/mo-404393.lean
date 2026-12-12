import OMAStatements.S_mo_404393
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof of MathOverflow 404393: Scissor congruence for foliated polygons (Hadwiger–Glur)

We prove all eight parts of `OMA.S_mo_404393.main`:
1. Symmetry, transitivity, and monotonicity of polygonal equidecomposability `Equidecomp`.
2. Any two equal-area horizontal rectangles are equidecomposable by translations alone,
   via repeated doubling/halving (`2`-piece translation) and a `3`-piece diagonal staircase
   translation cut.
3. Any finite pairwise-disjoint union of horizontal rectangles reduces by translations alone
   to a single horizontal rectangle of equal total area.
4. Every horizontal-base triangle is equidecomposable (via one `180°` half-turn and
   translations) to an equal-area horizontal parallelogram, which shears by `2`-piece
   translations to an equal-area horizontal rectangle.
5. Explicit irrational height-ratio instance `[0, 1] × [0, 1] ~ [0, √2] × [0, 1/√2]`.
-/

namespace OMA.P_mo_404393

open OMA.S_mo_404393

/-! ### Section 1: Foliation-preserving isometries, half-planes, and lines -/

private def isoId : FoliationIso := ⟨1, Or.inl rfl, 0, 0⟩

private def isoTrans (tx ty : ℝ) : FoliationIso := ⟨1, Or.inl rfl, tx, ty⟩

private def isoHalfTurn (tx ty : ℝ) : FoliationIso := ⟨-1, Or.inr rfl, tx, ty⟩

private lemma sign_mul_self (g : FoliationIso) : (g.sign : ℝ) * (g.sign : ℝ) = 1 := by
  rcases g.hsign with h | h <;> simp [h]

private lemma sign_ne_zero (g : FoliationIso) : (g.sign : ℝ) ≠ 0 := by
  rcases g.hsign with h | h <;> simp [h]

private def isoInv (g : FoliationIso) : FoliationIso :=
  ⟨g.sign, g.hsign, -(g.sign : ℝ) * g.tx, -(g.sign : ℝ) * g.ty⟩

private def isoComp (g₂ g₁ : FoliationIso) : FoliationIso :=
  ⟨g₂.sign * g₁.sign,
   by rcases g₂.hsign with h2 | h2 <;> rcases g₁.hsign with h1 | h1 <;> simp [h1, h2],
   (g₂.sign : ℝ) * g₁.tx + g₂.tx,
   (g₂.sign : ℝ) * g₁.ty + g₂.ty⟩

private lemma isoInv_apply_apply (g : FoliationIso) (p : ℝ × ℝ) :
    (isoInv g).apply (g.apply p) = p := by
  have hs := sign_mul_self g
  ext <;> dsimp [isoInv, FoliationIso.apply]
  · calc (g.sign : ℝ) * ((g.sign : ℝ) * p.1 + g.tx) + -(g.sign : ℝ) * g.tx
        = ((g.sign : ℝ) * (g.sign : ℝ)) * p.1 := by ring
      _ = p.1 := by rw [hs, one_mul]
  · calc (g.sign : ℝ) * ((g.sign : ℝ) * p.2 + g.ty) + -(g.sign : ℝ) * g.ty
        = ((g.sign : ℝ) * (g.sign : ℝ)) * p.2 := by ring
      _ = p.2 := by rw [hs, one_mul]

private lemma iso_apply_isoInv (g : FoliationIso) (q : ℝ × ℝ) :
    g.apply ((isoInv g).apply q) = q := by
  have hs := sign_mul_self g
  ext <;> dsimp [isoInv, FoliationIso.apply]
  · calc (g.sign : ℝ) * ((g.sign : ℝ) * q.1 + -(g.sign : ℝ) * g.tx) + g.tx
        = ((g.sign : ℝ) * (g.sign : ℝ)) * q.1 + (1 - (g.sign : ℝ) * (g.sign : ℝ)) * g.tx := by ring
      _ = q.1 := by rw [hs]; ring
  · calc (g.sign : ℝ) * ((g.sign : ℝ) * q.2 + -(g.sign : ℝ) * g.ty) + g.ty
        = ((g.sign : ℝ) * (g.sign : ℝ)) * q.2 + (1 - (g.sign : ℝ) * (g.sign : ℝ)) * g.ty := by ring
      _ = q.2 := by rw [hs]; ring

private lemma isoComp_apply (g₂ g₁ : FoliationIso) (p : ℝ × ℝ) :
    (isoComp g₂ g₁).apply p = g₂.apply (g₁.apply p) := by
  ext <;> dsimp [isoComp, FoliationIso.apply] <;> push_cast <;> ring

private def hpPullback (g : FoliationIso) (h : HalfPlane) : HalfPlane :=
  ⟨(g.sign : ℝ) * h.a, (g.sign : ℝ) * h.b, h.c - h.a * g.tx - h.b * g.ty⟩

private def piecePullback (g : FoliationIso) (P : PolyPiece) : PolyPiece :=
  P.map (hpPullback g)

private lemma mem_piecePullback_iff (g : FoliationIso) (P : PolyPiece) (p : ℝ × ℝ) :
    p ∈ (piecePullback g P).set ↔ g.apply p ∈ P.set := by
  simp only [PolyPiece.set, Set.mem_ofPred_eq, piecePullback, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, hpPullback, FoliationIso.apply]
  constructor <;> intro H h hh
  · have := H h hh; linarith
  · have := H h hh; linarith

private lemma mem_piece_append_iff (P Q : PolyPiece) (p : ℝ × ℝ) :
    p ∈ (P ++ Q).set ↔ p ∈ P.set ∧ p ∈ Q.set := by
  simp only [PolyPiece.set, Set.mem_ofPred_eq, List.mem_append]
  constructor
  · intro H; exact ⟨fun h hh => H h (Or.inl hh), fun h hh => H h (Or.inr hh)⟩
  · rintro ⟨H1, H2⟩ h (hh | hh)
    · exact H1 h hh
    · exact H2 h hh

private def linePullback (g : FoliationIso) (L : Line) : Line :=
  ⟨(g.sign : ℝ) * L.a, (g.sign : ℝ) * L.b, L.c - L.a * g.tx - L.b * g.ty,
   by
     have hs := sign_ne_zero g
     rcases L.nondeg with ha | hb
     · exact Or.inl (mul_ne_zero hs ha)
     · exact Or.inr (mul_ne_zero hs hb)⟩

private lemma linePullback_ne_iff (g : FoliationIso) (L : Line) (p : ℝ × ℝ) :
    (linePullback g L).a * p.1 + (linePullback g L).b * p.2 ≠ (linePullback g L).c ↔
    L.a * (g.apply p).1 + L.b * (g.apply p).2 ≠ L.c := by
  dsimp [linePullback, FoliationIso.apply]
  constructor <;> intro h heq <;> apply h <;> linarith

private def vLine (c : ℝ) : Line := ⟨1, 0, c, Or.inl one_ne_zero⟩

private def hLine (c : ℝ) : Line := ⟨0, 1, c, Or.inr one_ne_zero⟩

/-! ### Section 2: Symmetry, transitivity, and monotonicity of `Equidecomp` -/

private lemma equidecomp_symm (onlyTrans : Bool) (X Y : Set (ℝ × ℝ))
    (h : Equidecomp onlyTrans X Y) : Equidecomp onlyTrans Y X := by
  rcases h with ⟨pieces, lines, htrans, hX, hdisjX, hY, hdisjY⟩
  refine ⟨pieces.map (fun pg => (piecePullback (isoInv pg.2) pg.1, isoInv pg.2)), lines, ?_, ?_, ?_, ?_, ?_⟩
  · intro ho pg' hpg'
    rcases List.mem_map.mp hpg' with ⟨pg, hpg, rfl⟩
    exact htrans ho pg hpg
  · intro q hq
    rw [hY q hq]
    constructor
    · rintro ⟨pg, hpg, p, hpP, rfl⟩
      refine ⟨(piecePullback (isoInv pg.2) pg.1, isoInv pg.2),
        List.mem_map.mpr ⟨pg, hpg, rfl⟩, ?_⟩
      rw [mem_piecePullback_iff, isoInv_apply_apply]
      exact hpP
    · rintro ⟨pg', hpg', hq'⟩
      rcases List.mem_map.mp hpg' with ⟨pg, hpg, rfl⟩
      rw [mem_piecePullback_iff] at hq'
      exact ⟨pg, hpg, (isoInv pg.2).apply q, hq', iso_apply_isoInv pg.2 q⟩
  · intro i j hi hj hij q hq hqi hqj
    rw [List.length_map] at hi hj
    simp only [List.getElem_map, mem_piecePullback_iff] at hqi hqj
    exact hdisjY i j hi hj hij q hq
      ⟨(isoInv (pieces[i]).2).apply q, hqi, iso_apply_isoInv _ q⟩
      ⟨(isoInv (pieces[j]).2).apply q, hqj, iso_apply_isoInv _ q⟩
  · intro p hp
    rw [hX p hp]
    constructor
    · rintro ⟨pg, hpg, hpP⟩
      refine ⟨(piecePullback (isoInv pg.2) pg.1, isoInv pg.2),
        List.mem_map.mpr ⟨pg, hpg, rfl⟩, pg.2.apply p, ?_, isoInv_apply_apply pg.2 p⟩
      rw [mem_piecePullback_iff, isoInv_apply_apply]
      exact hpP
    · rintro ⟨pg', hpg', q, hq', hpq⟩
      rcases List.mem_map.mp hpg' with ⟨pg, hpg, rfl⟩
      rw [mem_piecePullback_iff] at hq'
      rw [← hpq]
      exact ⟨pg, hpg, hq'⟩
  · intro i j hi hj hij p hp ⟨q₁, hq₁, hp₁⟩ ⟨q₂, hq₂, hp₂⟩
    rw [List.length_map] at hi hj
    simp only [List.getElem_map, mem_piecePullback_iff] at hq₁ hq₂ hp₁ hp₂
    rw [hp₁] at hq₁
    rw [hp₂] at hq₂
    exact hdisjX i j hi hj hij p hp hq₁ hq₂

private lemma equidecomp_mono (X Y : Set (ℝ × ℝ))
    (h : Equidecomp true X Y) : Equidecomp false X Y := by
  rcases h with ⟨pieces, lines, _, hX, hdisjX, hY, hdisjY⟩
  exact ⟨pieces, lines, (fun hc => by cases hc), hX, hdisjX, hY, hdisjY⟩

private lemma list_flatMap_getElem {α β γ : Type*} (l₁ : List α) (l₂ : List β)
    (f : α → β → γ) (k : ℕ) (hk : k < (l₁.flatMap fun a => l₂.map (f a)).length) :
    ∃ (i : ℕ) (j : ℕ) (hi : i < l₁.length) (hj : j < l₂.length),
      k = i * l₂.length + j ∧
      (l₁.flatMap fun a => l₂.map (f a))[k] = f (l₁[i]) (l₂[j]) := by
  induction l₁ generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map] at hk ⊢
    by_cases hkl : k < l₂.length
    · refine ⟨0, k, Nat.zero_lt_succ _, hkl, by simp, ?_⟩
      rw [List.getElem_append_left (by simp [hkl]), List.getElem_map]
      rfl
    · have hk' : k - l₂.length < (t.flatMap fun a => l₂.map (f a)).length := by omega
      rcases ih (k - l₂.length) hk' with ⟨i, j, hi, hj, hidx, hval⟩
      refine ⟨i + 1, j, Nat.succ_lt_succ hi, hj, ?_, ?_⟩
      · calc k = l₂.length + (k - l₂.length) := by omega
          _ = l₂.length + (i * l₂.length + j) := by rw [hidx]
          _ = (i + 1) * l₂.length + j := by ring
      · rw [List.getElem_append_right (by simp; omega)]
        simpa [List.length_map] using hval

private lemma equidecomp_trans (onlyTrans : Bool) (X Y Z : Set (ℝ × ℝ))
    (hXY : Equidecomp onlyTrans X Y) (hYZ : Equidecomp onlyTrans Y Z) :
    Equidecomp onlyTrans X Z := by
  rcases hXY with ⟨p₁, l₁, ht₁, hX, hdisjX, hY₁, hdisjY₁⟩
  rcases hYZ with ⟨p₂, l₂, ht₂, hY₂, hdisjY₂, hZ, hdisjZ⟩
  let mk : (PolyPiece × FoliationIso) → (PolyPiece × FoliationIso) → (PolyPiece × FoliationIso) :=
    fun pg₁ pg₂ => (pg₁.1 ++ piecePullback pg₁.2 pg₂.1, isoComp pg₂.2 pg₁.2)
  let pieces := p₁.flatMap fun pg₁ => p₂.map (mk pg₁)
  let l₁₂ := l₁ ++ l₂
  let lines := l₁₂ ++
    (p₁.flatMap fun pg₁ => l₁₂.map (linePullback pg₁.2)) ++
    (p₂.flatMap fun pg₂ => l₁₂.map (linePullback (isoInv pg₂.2)))
  have hU_l1 : ∀ p : ℝ × ℝ, (∀ L ∈ lines, L.a * p.1 + L.b * p.2 ≠ L.c) →
      ∀ L ∈ l₁, L.a * p.1 + L.b * p.2 ≠ L.c := fun p hp L hL =>
    hp L (by simp [lines, l₁₂, hL])
  have hU_l2 : ∀ p : ℝ × ℝ, (∀ L ∈ lines, L.a * p.1 + L.b * p.2 ≠ L.c) →
      ∀ L ∈ l₂, L.a * p.1 + L.b * p.2 ≠ L.c := fun p hp L hL =>
    hp L (by simp [lines, l₁₂, hL])
  have hU_push1 : ∀ p : ℝ × ℝ, (∀ L ∈ lines, L.a * p.1 + L.b * p.2 ≠ L.c) →
      ∀ pg₁ ∈ p₁, ∀ L ∈ l₁, L.a * (pg₁.2.apply p).1 + L.b * (pg₁.2.apply p).2 ≠ L.c := by
    intro p hp pg₁ hpg₁ L hL
    have hmem : linePullback pg₁.2 L ∈ lines := by
      simp only [lines, l₁₂, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inl (Or.inr ⟨pg₁, hpg₁, L, Or.inl hL, rfl⟩)
    exact (linePullback_ne_iff pg₁.2 L p).mp (hp _ hmem)
  have hU_push2 : ∀ p : ℝ × ℝ, (∀ L ∈ lines, L.a * p.1 + L.b * p.2 ≠ L.c) →
      ∀ pg₁ ∈ p₁, ∀ L ∈ l₂, L.a * (pg₁.2.apply p).1 + L.b * (pg₁.2.apply p).2 ≠ L.c := by
    intro p hp pg₁ hpg₁ L hL
    have hmem : linePullback pg₁.2 L ∈ lines := by
      simp only [lines, l₁₂, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inl (Or.inr ⟨pg₁, hpg₁, L, Or.inr hL, rfl⟩)
    exact (linePullback_ne_iff pg₁.2 L p).mp (hp _ hmem)
  have hU_pull1 : ∀ r : ℝ × ℝ, (∀ L ∈ lines, L.a * r.1 + L.b * r.2 ≠ L.c) →
      ∀ pg₂ ∈ p₂, ∀ L ∈ l₁,
        L.a * ((isoInv pg₂.2).apply r).1 + L.b * ((isoInv pg₂.2).apply r).2 ≠ L.c := by
    intro r hr pg₂ hpg₂ L hL
    have hmem : linePullback (isoInv pg₂.2) L ∈ lines := by
      simp only [lines, l₁₂, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨pg₂, hpg₂, L, Or.inl hL, rfl⟩
    exact (linePullback_ne_iff (isoInv pg₂.2) L r).mp (hr _ hmem)
  have hU_pull2 : ∀ r : ℝ × ℝ, (∀ L ∈ lines, L.a * r.1 + L.b * r.2 ≠ L.c) →
      ∀ pg₂ ∈ p₂, ∀ L ∈ l₂,
        L.a * ((isoInv pg₂.2).apply r).1 + L.b * ((isoInv pg₂.2).apply r).2 ≠ L.c := by
    intro r hr pg₂ hpg₂ L hL
    have hmem : linePullback (isoInv pg₂.2) L ∈ lines := by
      simp only [lines, l₁₂, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨pg₂, hpg₂, L, Or.inr hL, rfl⟩
    exact (linePullback_ne_iff (isoInv pg₂.2) L r).mp (hr _ hmem)
  refine ⟨pieces, lines, ?_, ?_, ?_, ?_, ?_⟩
  · intro ho pg hpg
    simp only [pieces, List.mem_flatMap, List.mem_map] at hpg
    rcases hpg with ⟨pg₁, hpg₁, pg₂, hpg₂, rfl⟩
    dsimp [mk, isoComp]
    rw [ht₁ ho pg₁ hpg₁, ht₂ ho pg₂ hpg₂]
    rfl
  · intro p hp
    rw [hX p (hU_l1 p hp)]
    constructor
    · rintro ⟨pg₁, hpg₁, hp₁⟩
      have hqY : pg₁.2.apply p ∈ Y :=
        (hY₁ (pg₁.2.apply p) (hU_push1 p hp pg₁ hpg₁)).mpr ⟨pg₁, hpg₁, p, hp₁, rfl⟩
      rcases (hY₂ (pg₁.2.apply p) (hU_push2 p hp pg₁ hpg₁)).mp hqY with ⟨pg₂, hpg₂, hq₂⟩
      refine ⟨mk pg₁ pg₂, ?_, ?_⟩
      · simp only [pieces, List.mem_flatMap, List.mem_map]
        exact ⟨pg₁, hpg₁, pg₂, hpg₂, rfl⟩
      · rw [mem_piece_append_iff, mem_piecePullback_iff]
        exact ⟨hp₁, hq₂⟩
    · rintro ⟨pg, hpg, hpP⟩
      simp only [pieces, List.mem_flatMap, List.mem_map] at hpg
      rcases hpg with ⟨pg₁, hpg₁, pg₂, _, rfl⟩
      rw [mem_piece_append_iff] at hpP
      exact ⟨pg₁, hpg₁, hpP.1⟩
  · intro k₁ k₂ hk₁ hk₂ hne p hp hp₁ hp₂
    rcases list_flatMap_getElem p₁ p₂ mk k₁ hk₁ with ⟨i₁, j₁, hi₁, hj₁, hidx₁, hval₁⟩
    rcases list_flatMap_getElem p₁ p₂ mk k₂ hk₂ with ⟨i₂, j₂, hi₂, hj₂, hidx₂, hval₂⟩
    rw [hval₁, mem_piece_append_iff, mem_piecePullback_iff] at hp₁
    rw [hval₂, mem_piece_append_iff, mem_piecePullback_iff] at hp₂
    by_cases hi : i₁ = i₂
    · subst hi
      have hj : j₁ ≠ j₂ := by intro h; subst h; exact hne (by rw [hidx₁, hidx₂])
      exact hdisjY₂ j₁ j₂ hj₁ hj₂ hj _ (hU_push2 p hp _ (List.getElem_mem hi₁)) hp₁.2 hp₂.2
    · exact hdisjX i₁ i₂ hi₁ hi₂ hi p (hU_l1 p hp) hp₁.1 hp₂.1
  · intro r hr
    rw [hZ r (hU_l2 r hr)]
    constructor
    · rintro ⟨pg₂, hpg₂, q, hq₂, hqr⟩
      have hq_eq : q = (isoInv pg₂.2).apply r := by rw [← hqr, isoInv_apply_apply]
      rw [hq_eq] at hq₂
      have hqY : (isoInv pg₂.2).apply r ∈ Y :=
        (hY₂ _ (hU_pull2 r hr pg₂ hpg₂)).mpr ⟨pg₂, hpg₂, hq₂⟩
      rcases (hY₁ _ (hU_pull1 r hr pg₂ hpg₂)).mp hqY with ⟨pg₁, hpg₁, p, hp₁, hpq⟩
      refine ⟨mk pg₁ pg₂, ?_, p, ?_, ?_⟩
      · simp only [pieces, List.mem_flatMap, List.mem_map]
        exact ⟨pg₁, hpg₁, pg₂, hpg₂, rfl⟩
      · rw [mem_piece_append_iff, mem_piecePullback_iff, hpq]
        exact ⟨hp₁, hq₂⟩
      · dsimp [mk]
        rw [isoComp_apply, hpq, iso_apply_isoInv]
    · rintro ⟨pg, hpg, p, hpP, hpr⟩
      simp only [pieces, List.mem_flatMap, List.mem_map] at hpg
      rcases hpg with ⟨pg₁, _, pg₂, hpg₂, rfl⟩
      rw [mem_piece_append_iff, mem_piecePullback_iff] at hpP
      dsimp [mk] at hpr
      rw [isoComp_apply] at hpr
      exact ⟨pg₂, hpg₂, pg₁.2.apply p, hpP.2, hpr⟩
  · intro k₁ k₂ hk₁ hk₂ hne r hr ⟨pA, hpA, hrA⟩ ⟨pB, hpB, hrB⟩
    rcases list_flatMap_getElem p₁ p₂ mk k₁ hk₁ with ⟨i₁, j₁, hi₁, hj₁, hidx₁, hval₁⟩
    rcases list_flatMap_getElem p₁ p₂ mk k₂ hk₂ with ⟨i₂, j₂, hi₂, hj₂, hidx₂, hval₂⟩
    rw [hval₁] at hpA hrA
    rw [hval₂] at hpB hrB
    rw [mem_piece_append_iff, mem_piecePullback_iff] at hpA hpB
    dsimp [mk] at hrA hrB
    rw [isoComp_apply] at hrA hrB
    by_cases hj : j₁ = j₂
    · subst hj
      have hi : i₁ ≠ i₂ := by intro h; subst h; exact hne (by rw [hidx₁, hidx₂])
      have hqeq : (p₁[i₁]).2.apply pA = (p₁[i₂]).2.apply pB := by
        calc (p₁[i₁]).2.apply pA
            = (isoInv (p₂[j₁]).2).apply r := by rw [← hrA, isoInv_apply_apply]
          _ = (p₁[i₂]).2.apply pB := by rw [← hrB, isoInv_apply_apply]
      have hqU1 := hU_pull1 r hr _ (List.getElem_mem hj₁)
      have hq1 : (isoInv (p₂[j₁]).2).apply r = (p₁[i₁]).2.apply pA := by
        rw [← hrA, isoInv_apply_apply]
      rw [hq1] at hqU1
      exact hdisjY₁ i₁ i₂ hi₁ hi₂ hi _ hqU1 ⟨pA, hpA.1, rfl⟩ ⟨pB, hpB.1, hqeq.symm⟩
    · exact hdisjZ j₁ j₂ hj₁ hj₂ hj r (hU_l2 r hr)
        ⟨(p₁[i₁]).2.apply pA, hpA.2, hrA⟩ ⟨(p₁[i₂]).2.apply pB, hpB.2, hrB⟩

/-! ### Section 3: Helper constructors (disjoint union, rectangle translation, doubling/halving, staircase) -/

private def rectPiece (x₀ y₀ a b : ℝ) : PolyPiece :=
  [⟨-1, 0, -x₀⟩, ⟨1, 0, x₀ + a⟩, ⟨0, -1, -y₀⟩, ⟨0, 1, y₀ + b⟩]

private lemma mem_rectPiece_iff (x₀ y₀ a b : ℝ) (p : ℝ × ℝ) :
    p ∈ (rectPiece x₀ y₀ a b).set ↔ p ∈ openRect x₀ y₀ a b := by
  simp only [rectPiece, PolyPiece.set, openRect, Set.mem_ofPred_eq, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma equidecomp_rect_translate (x₀ y₀ a b : ℝ) :
    Equidecomp true (openRect x₀ y₀ a b) (openRect 0 0 a b) := by
  refine ⟨[(rectPiece x₀ y₀ a b, isoTrans (-x₀) (-y₀))], [], ?_, ?_, ?_, ?_, ?_⟩
  · intro _ pg hpg; simp only [List.mem_singleton] at hpg; rw [hpg]; rfl
  · intro p _
    simp only [List.mem_singleton, exists_eq_left, mem_rectPiece_iff]
  · intro i j hi hj hij
    simp only [List.length_singleton] at hi hj; omega
  · intro q _
    simp only [List.mem_singleton, exists_eq_left, mem_rectPiece_iff, isoTrans, FoliationIso.apply,
      Int.cast_one, one_mul]
    constructor
    · intro hq
      refine ⟨(q.1 + x₀, q.2 + y₀), ?_, by ext <;> simp⟩
      simp only [openRect, Set.mem_ofPred_eq] at hq ⊢
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨p, hp, rfl⟩
      simp only [openRect, Set.mem_ofPred_eq] at hp ⊢
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro i j hi hj hij
    simp only [List.length_singleton] at hi hj; omega

private lemma equidecomp_rect_translate_to (x₀ y₀ x₁ y₁ a b : ℝ) :
    Equidecomp true (openRect x₀ y₀ a b) (openRect x₁ y₁ a b) :=
  equidecomp_trans true _ (openRect 0 0 a b) _
    (equidecomp_rect_translate x₀ y₀ a b)
    (equidecomp_symm true _ _ (equidecomp_rect_translate x₁ y₁ a b))

private lemma equidecomp_empty : Equidecomp true (∅ : Set (ℝ × ℝ)) ∅ := by
  refine ⟨[], [], ?_, ?_, ?_, ?_, ?_⟩ <;> simp

private lemma equidecomp_disjUnion (onlyTrans : Bool) {X₁ X₂ Y₁ Y₂ : Set (ℝ × ℝ)}
    (h1 : Equidecomp onlyTrans X₁ Y₁) (h2 : Equidecomp onlyTrans X₂ Y₂)
    (hXdisj : Disjoint X₁ X₂) (hYdisj : Disjoint Y₁ Y₂) :
    Equidecomp onlyTrans (X₁ ∪ X₂) (Y₁ ∪ Y₂) := by
  rcases h1 with ⟨p₁, l₁, ht₁, hX₁, hdX₁, hY₁, hdY₁⟩
  rcases h2 with ⟨p₂, l₂, ht₂, hX₂, hdX₂, hY₂, hdY₂⟩
  refine ⟨p₁ ++ p₂, l₁ ++ l₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro ho pg hpg
    rcases List.mem_append.mp hpg with h | h
    · exact ht₁ ho pg h
    · exact ht₂ ho pg h
  · intro p hp
    have hp1 : ∀ L ∈ l₁, L.a * p.1 + L.b * p.2 ≠ L.c := fun L hL => hp L (List.mem_append_left _ hL)
    have hp2 : ∀ L ∈ l₂, L.a * p.1 + L.b * p.2 ≠ L.c := fun L hL => hp L (List.mem_append_right _ hL)
    simp only [Set.mem_union, List.mem_append]
    rw [hX₁ p hp1, hX₂ p hp2]
    constructor
    · rintro (⟨pg, hpg, h⟩ | ⟨pg, hpg, h⟩)
      · exact ⟨pg, Or.inl hpg, h⟩
      · exact ⟨pg, Or.inr hpg, h⟩
    · rintro ⟨pg, hpg | hpg, h⟩
      · exact Or.inl ⟨pg, hpg, h⟩
      · exact Or.inr ⟨pg, hpg, h⟩
  · intro i j hi hj hij p hp hpi hpj
    have hp1 : ∀ L ∈ l₁, L.a * p.1 + L.b * p.2 ≠ L.c := fun L hL => hp L (List.mem_append_left _ hL)
    have hp2 : ∀ L ∈ l₂, L.a * p.1 + L.b * p.2 ≠ L.c := fun L hL => hp L (List.mem_append_right _ hL)
    rw [List.length_append] at hi hj
    by_cases hi1 : i < p₁.length <;> by_cases hj1 : j < p₁.length
    · rw [List.getElem_append_left hi1] at hpi
      rw [List.getElem_append_left hj1] at hpj
      exact hdX₁ i j hi1 hj1 hij p hp1 hpi hpj
    · rw [List.getElem_append_left hi1] at hpi
      rw [List.getElem_append_right (Nat.not_lt.mp hj1)] at hpj
      have h1m : p ∈ X₁ := (hX₁ p hp1).mpr ⟨_, List.getElem_mem hi1, hpi⟩
      have h2m : p ∈ X₂ := (hX₂ p hp2).mpr ⟨_, List.getElem_mem (by omega), hpj⟩
      exact Set.disjoint_left.mp hXdisj h1m h2m
    · rw [List.getElem_append_right (Nat.not_lt.mp hi1)] at hpi
      rw [List.getElem_append_left hj1] at hpj
      have h1m : p ∈ X₁ := (hX₁ p hp1).mpr ⟨_, List.getElem_mem hj1, hpj⟩
      have h2m : p ∈ X₂ := (hX₂ p hp2).mpr ⟨_, List.getElem_mem (by omega), hpi⟩
      exact Set.disjoint_left.mp hXdisj h1m h2m
    · rw [List.getElem_append_right (Nat.not_lt.mp hi1)] at hpi
      rw [List.getElem_append_right (Nat.not_lt.mp hj1)] at hpj
      exact hdX₂ (i - p₁.length) (j - p₁.length) (by omega) (by omega) (by omega) p hp2 hpi hpj
  · intro q hq
    have hq1 : ∀ L ∈ l₁, L.a * q.1 + L.b * q.2 ≠ L.c := fun L hL => hq L (List.mem_append_left _ hL)
    have hq2 : ∀ L ∈ l₂, L.a * q.1 + L.b * q.2 ≠ L.c := fun L hL => hq L (List.mem_append_right _ hL)
    simp only [Set.mem_union, List.mem_append]
    rw [hY₁ q hq1, hY₂ q hq2]
    constructor
    · rintro (⟨pg, hpg, h⟩ | ⟨pg, hpg, h⟩)
      · exact ⟨pg, Or.inl hpg, h⟩
      · exact ⟨pg, Or.inr hpg, h⟩
    · rintro ⟨pg, hpg | hpg, h⟩
      · exact Or.inl ⟨pg, hpg, h⟩
      · exact Or.inr ⟨pg, hpg, h⟩
  · intro i j hi hj hij q hq hqi hqj
    have hq1 : ∀ L ∈ l₁, L.a * q.1 + L.b * q.2 ≠ L.c := fun L hL => hq L (List.mem_append_left _ hL)
    have hq2 : ∀ L ∈ l₂, L.a * q.1 + L.b * q.2 ≠ L.c := fun L hL => hq L (List.mem_append_right _ hL)
    rw [List.length_append] at hi hj
    by_cases hi1 : i < p₁.length <;> by_cases hj1 : j < p₁.length
    · rw [List.getElem_append_left hi1] at hqi
      rw [List.getElem_append_left hj1] at hqj
      exact hdY₁ i j hi1 hj1 hij q hq1 hqi hqj
    · rw [List.getElem_append_left hi1] at hqi
      rw [List.getElem_append_right (Nat.not_lt.mp hj1)] at hqj
      have h1m : q ∈ Y₁ := (hY₁ q hq1).mpr ⟨_, List.getElem_mem hi1, hqi⟩
      have h2m : q ∈ Y₂ := (hY₂ q hq2).mpr ⟨_, List.getElem_mem (by omega), hqj⟩
      exact Set.disjoint_left.mp hYdisj h1m h2m
    · rw [List.getElem_append_right (Nat.not_lt.mp hi1)] at hqi
      rw [List.getElem_append_left hj1] at hqj
      have h1m : q ∈ Y₁ := (hY₁ q hq1).mpr ⟨_, List.getElem_mem hj1, hqj⟩
      have h2m : q ∈ Y₂ := (hY₂ q hq2).mpr ⟨_, List.getElem_mem (by omega), hqi⟩
      exact Set.disjoint_left.mp hYdisj h1m h2m
    · rw [List.getElem_append_right (Nat.not_lt.mp hi1)] at hqi
      rw [List.getElem_append_right (Nat.not_lt.mp hj1)] at hqj
      exact hdY₂ (i - p₁.length) (j - p₁.length) (by omega) (by omega) (by omega) q hq2 hqi hqj

private lemma equidecomp_rect_split_x (a₁ a₂ b : ℝ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    Equidecomp true (openRect 0 0 a₁ b ∪ openRect a₁ 0 a₂ b) (openRect 0 0 (a₁ + a₂) b) := by
  let P₁ := rectPiece 0 0 a₁ b
  let P₂ := rectPiece a₁ 0 a₂ b
  refine ⟨[(P₁, isoId), (P₂, isoId)], [vLine a₁], ?_, ?_, ?_, ?_, ?_⟩
  · intro _ pg hpg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpg
    rcases hpg with rfl | rfl <;> rfl
  · intro p _
    simp only [Set.mem_union, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, P₁, P₂, mem_rectPiece_iff]
  · intro i j hi hj hij p _ hpi hpj
    simp only [List.length_cons, List.length_nil] at hi hj
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, P₁, P₂, mem_rectPiece_iff,
        openRect, Set.mem_ofPred_eq] at hpi hpj
      linarith
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, P₁, P₂, mem_rectPiece_iff,
        openRect, Set.mem_ofPred_eq] at hpi hpj
      linarith
  · intro q hq
    have hqa : q.1 ≠ a₁ := by
      have := hq (vLine a₁) (List.mem_singleton_self _)
      dsimp [vLine] at this; intro heq; apply this; linarith
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      P₁, P₂, mem_rectPiece_iff, isoId, FoliationIso.apply, Int.cast_one, one_mul, add_zero,
      exists_eq_right, openRect, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hq1, hq2, hq3, hq4⟩
      rcases lt_or_gt_of_ne hqa with hlt | hgt
      · exact Or.inl ⟨hq1, by linarith, hq3, by linarith⟩
      · exact Or.inr ⟨hgt, by linarith, hq3, by linarith⟩
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h1, by linarith, h3, h4⟩
      · exact ⟨by linarith, by linarith, h3, h4⟩
  · intro i j hi hj hij q _ ⟨p₁, hp₁, hq₁⟩ ⟨p₂, hp₂, hq₂⟩
    simp only [List.length_cons, List.length_nil] at hi hj
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, P₁, P₂, mem_rectPiece_iff,
        isoId, FoliationIso.apply, Int.cast_one, one_mul, add_zero, openRect,
        Set.mem_ofPred_eq] at hp₁ hp₂ hq₁ hq₂
      have h1x : p₁.1 = q.1 := by simpa using congrArg Prod.fst hq₁
      have h2x : p₂.1 = q.1 := by simpa using congrArg Prod.fst hq₂
      linarith
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, P₁, P₂, mem_rectPiece_iff,
        isoId, FoliationIso.apply, Int.cast_one, one_mul, add_zero, openRect,
        Set.mem_ofPred_eq] at hp₁ hp₂ hq₁ hq₂
      have h1x : p₁.1 = q.1 := by simpa using congrArg Prod.fst hq₁
      have h2x : p₂.1 = q.1 := by simpa using congrArg Prod.fst hq₂
      linarith

/-! ### Section 4: Equal-area horizontal rectangles are translation-equidecomposable -/

private lemma rect_double_half (a b : ℝ) (_ha : 0 < a) (_hb : 0 < b) :
    Equidecomp true (openRect 0 0 a b) (openRect 0 0 (2 * a) (b / 2)) := by
  let P₁ := rectPiece 0 0 a (b / 2)
  let P₂ := rectPiece 0 (b / 2) a (b / 2)
  refine ⟨[(P₁, isoId), (P₂, isoTrans a (-(b / 2)))], [hLine (b / 2), vLine a], ?_, ?_, ?_, ?_, ?_⟩
  · intro _ pg hpg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpg
    rcases hpg with rfl | rfl <;> rfl
  · intro p hp
    have hpy : p.2 ≠ b / 2 := by
      have := hp (hLine (b / 2)) (by simp)
      dsimp [hLine] at this; intro heq; apply this; linarith
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      P₁, P₂, mem_rectPiece_iff, openRect, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases lt_or_gt_of_ne hpy with hlt | hgt
      · exact Or.inl ⟨h1, h2, h3, by linarith⟩
      · exact Or.inr ⟨h1, h2, hgt, by linarith⟩
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h1, h2, h3, by linarith⟩
      · exact ⟨h1, h2, by linarith, by linarith⟩
  · intro i j hi hj hij p _ hpi hpj
    simp only [List.length_cons, List.length_nil] at hi hj
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, P₁, P₂, mem_rectPiece_iff,
        openRect, Set.mem_ofPred_eq] at hpi hpj; linarith
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, P₁, P₂, mem_rectPiece_iff,
        openRect, Set.mem_ofPred_eq] at hpi hpj; linarith
  · intro q hq
    have hqx : q.1 ≠ a := by
      have := hq (vLine a) (by simp)
      dsimp [vLine] at this; intro heq; apply this; linarith
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      P₁, P₂, mem_rectPiece_iff, isoId, isoTrans, FoliationIso.apply, Int.cast_one, one_mul,
      add_zero, exists_eq_right, openRect, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases lt_or_gt_of_ne hqx with hlt | hgt
      · exact Or.inl ⟨h1, by linarith, h3, by linarith⟩
      · refine Or.inr ⟨(q.1 - a, q.2 + b / 2), ⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
        ext <;> dsimp <;> ring
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩)
      · exact ⟨h1, by linarith, h3, by linarith⟩
      · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro i j hi hj hij q _ ⟨p₁, hp₁, hq₁⟩ ⟨p₂, hp₂, hq₂⟩
    simp only [List.length_cons, List.length_nil] at hi hj
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, P₁, P₂, mem_rectPiece_iff,
        isoId, isoTrans, FoliationIso.apply, Int.cast_one, one_mul, add_zero, openRect,
        Set.mem_ofPred_eq] at hp₁ hp₂ hq₁ hq₂
      have h1x : p₁.1 = q.1 := by simpa using congrArg Prod.fst hq₁
      have h2x : p₂.1 + a = q.1 := by simpa using congrArg Prod.fst hq₂
      linarith
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, P₁, P₂, mem_rectPiece_iff,
        isoId, isoTrans, FoliationIso.apply, Int.cast_one, one_mul, add_zero, openRect,
        Set.mem_ofPred_eq] at hp₁ hp₂ hq₁ hq₂
      have h1x : p₁.1 + a = q.1 := by simpa using congrArg Prod.fst hq₁
      have h2x : p₂.1 = q.1 := by simpa using congrArg Prod.fst hq₂
      linarith

private lemma rect_pow2_scale (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    Equidecomp true (openRect 0 0 a b) (openRect 0 0 (2 ^ k * a) (b / 2 ^ k)) := by
  induction k with
  | zero =>
    have h1 : (2 : ℝ) ^ 0 * a = a := by ring
    have h2 : b / (2 : ℝ) ^ 0 = b := by ring
    rw [h1, h2]
    exact equidecomp_rect_translate_to 0 0 0 0 a b
  | succ k ih =>
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hstep := rect_double_half (2 ^ k * a) (b / 2 ^ k) (by positivity) (by positivity)
    have h1 : 2 * (2 ^ k * a) = 2 ^ (k + 1) * a := by ring
    have h2 : b / 2 ^ k / 2 = b / 2 ^ (k + 1) := by ring
    rw [h1, h2] at hstep
    exact equidecomp_trans true _ _ _ ih hstep

private lemma rect_staircase (a b c d : ℝ) (_ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (_hd : 0 < d)
    (harea : a * b = c * d) (hac : a < c) (hc2a : c ≤ 2 * a) :
    Equidecomp true (openRect 0 0 a b) (openRect 0 0 c d) := by
  have hdb : d < b := by nlinarith
  have hb2d : b ≤ 2 * d := by nlinarith
  let P₁ : PolyPiece :=
    [⟨-1, 0, 0⟩, ⟨1, 0, a⟩, ⟨0, -1, 0⟩, ⟨0, 1, d⟩, ⟨b, c, b * c⟩]
  let P₂ : PolyPiece :=
    [⟨-1, 0, 0⟩, ⟨1, 0, a⟩, ⟨0, -1, -d⟩, ⟨0, 1, b⟩, ⟨b, c, b * c⟩]
  let P₃ : PolyPiece :=
    [⟨-1, 0, 0⟩, ⟨1, 0, a⟩, ⟨0, -1, 0⟩, ⟨0, 1, b⟩, ⟨-b, -c, -(b * c)⟩]
  have hP₁ : ∀ p : ℝ × ℝ, p ∈ P₁.set ↔
      0 < p.1 ∧ p.1 < a ∧ 0 < p.2 ∧ p.2 < d ∧ b * p.1 + c * p.2 < b * c := by
    intro p
    simp only [P₁, PolyPiece.set, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hP₂ : ∀ p : ℝ × ℝ, p ∈ P₂.set ↔
      0 < p.1 ∧ p.1 < a ∧ d < p.2 ∧ p.2 < b ∧ b * p.1 + c * p.2 < b * c := by
    intro p
    simp only [P₂, PolyPiece.set, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hP₃ : ∀ p : ℝ × ℝ, p ∈ P₃.set ↔
      0 < p.1 ∧ p.1 < a ∧ 0 < p.2 ∧ p.2 < b ∧ b * c < b * p.1 + c * p.2 := by
    intro p
    simp only [P₃, PolyPiece.set, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  let diagLine : Line := ⟨b, c, b * c, Or.inl (ne_of_gt hb)⟩
  refine ⟨[(P₁, isoId), (P₂, isoTrans a (-d)), (P₃, isoTrans (c - a) (d - b))],
    [hLine d, vLine a, diagLine], ?_, ?_, ?_, ?_, ?_⟩
  · intro _ pg hpg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpg
    rcases hpg with rfl | rfl | rfl <;> rfl
  · intro p hp
    have hpd : p.2 ≠ d := by
      have := hp (hLine d) (by simp); dsimp [hLine] at this; intro heq; apply this; linarith
    have hpdiag : b * p.1 + c * p.2 ≠ b * c := by
      have := hp diagLine (by simp); dsimp [diagLine] at this; exact this
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      hP₁, hP₂, hP₃, openRect, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases lt_or_gt_of_ne hpdiag with hlt | hgt
      · rcases lt_or_gt_of_ne hpd with hyd | hyd
        · exact Or.inl ⟨h1, by linarith, h3, hyd, hlt⟩
        · exact Or.inr (Or.inl ⟨h1, by linarith, hyd, by linarith, hlt⟩)
      · exact Or.inr (Or.inr ⟨h1, by linarith, h3, by linarith, hgt⟩)
    · rintro (⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, h3, h4, _⟩)
      · exact ⟨h1, by linarith, h3, by linarith⟩
      · exact ⟨h1, by linarith, by linarith, by linarith⟩
      · exact ⟨h1, by linarith, h3, by linarith⟩
  · intro i j hi hj hij p _ hpi hpj
    simp only [List.length_cons, List.length_nil] at hi hj
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨
        (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, hP₁, hP₂, hP₃] at hpi hpj
      linarith
  · intro q hq
    have hqa : q.1 ≠ a := by
      have := hq (vLine a) (by simp); dsimp [vLine] at this; intro heq; apply this; linarith
    have hqdiag : b * q.1 + c * q.2 ≠ b * c := by
      have := hq diagLine (by simp); dsimp [diagLine] at this; exact this
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      hP₁, hP₂, hP₃, isoId, isoTrans, FoliationIso.apply, Int.cast_one, one_mul, add_zero,
      exists_eq_right, openRect, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases lt_or_gt_of_ne hqdiag with hlt | hgt
      · rcases lt_or_gt_of_ne hqa with hxa | hxa
        · exact Or.inl ⟨h1, hxa, h3, by linarith, hlt⟩
        · refine Or.inr (Or.inl ⟨(q.1 - a, q.2 + d), ⟨?_, ?_, ?_, ?_, ?_⟩, by ext <;> dsimp <;> ring⟩)
          · linarith
          · linarith
          · linarith
          · nlinarith
          · nlinarith
      · refine Or.inr (Or.inr ⟨(q.1 - (c - a), q.2 - (d - b)), ⟨?_, ?_, ?_, ?_, ?_⟩,
          by ext <;> dsimp <;> ring⟩)
        · nlinarith
        · linarith
        · linarith
        · linarith
        · nlinarith
    · rintro (⟨h1, h2, h3, h4, _⟩ | ⟨p, ⟨h1, h2, h3, h4, h5⟩, rfl⟩ | ⟨p, ⟨h1, h2, h3, h4, h5⟩, rfl⟩)
      · exact ⟨h1, by linarith, h3, by linarith⟩
      · exact ⟨by linarith, by nlinarith, by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith, by nlinarith, by linarith⟩
  · intro i j hi hj hij q _ ⟨p₁, hp₁, hq₁⟩ ⟨p₂, hp₂, hq₂⟩
    simp only [List.length_cons, List.length_nil] at hi hj
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨
        (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, hP₁, hP₂, isoId, isoTrans,
        FoliationIso.apply, Int.cast_one, one_mul, add_zero] at hp₁ hp₂ hq₁ hq₂
      have h1x : p₁.1 = q.1 := by simpa using congrArg Prod.fst hq₁
      have h2x : p₂.1 + a = q.1 := by simpa using congrArg Prod.fst hq₂
      linarith
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, hP₁, hP₃, isoId, isoTrans,
        FoliationIso.apply, Int.cast_one, one_mul, add_zero] at hp₁ hp₂ hq₁ hq₂
      have h1x : p₁.1 = q.1 := by simpa using congrArg Prod.fst hq₁
      have h1y : p₁.2 = q.2 := by simpa using congrArg Prod.snd hq₁
      have h2x : p₂.1 + (c - a) = q.1 := by simpa using congrArg Prod.fst hq₂
      have h2y : p₂.2 + (d - b) = q.2 := by simpa using congrArg Prod.snd hq₂
      have hx : p₁.1 = p₂.1 + (c - a) := by linarith
      have hy : p₁.2 = p₂.2 + (d - b) := by linarith
      rw [hx, hy] at hp₁
      nlinarith
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, hP₁, hP₂, isoId, isoTrans,
        FoliationIso.apply, Int.cast_one, one_mul, add_zero] at hp₁ hp₂ hq₁ hq₂
      have h1x : p₁.1 + a = q.1 := by simpa using congrArg Prod.fst hq₁
      have h2x : p₂.1 = q.1 := by simpa using congrArg Prod.fst hq₂
      linarith
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, hP₂, hP₃, isoTrans,
        FoliationIso.apply, Int.cast_one, one_mul] at hp₁ hp₂ hq₁ hq₂
      have h1x : p₁.1 + a = q.1 := by simpa using congrArg Prod.fst hq₁
      have h1y : p₁.2 + -d = q.2 := by simpa using congrArg Prod.snd hq₁
      have h2x : p₂.1 + (c - a) = q.1 := by simpa using congrArg Prod.fst hq₂
      have h2y : p₂.2 + (d - b) = q.2 := by simpa using congrArg Prod.snd hq₂
      have hx : p₁.1 = p₂.1 + (c - a) - a := by linarith
      have hy : p₁.2 = p₂.2 + (d - b) + d := by linarith
      rw [hx, hy] at hp₁
      nlinarith
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, hP₁, hP₃, isoId, isoTrans,
        FoliationIso.apply, Int.cast_one, one_mul, add_zero] at hp₁ hp₂ hq₁ hq₂
      have h1x : p₁.1 + (c - a) = q.1 := by simpa using congrArg Prod.fst hq₁
      have h1y : p₁.2 + (d - b) = q.2 := by simpa using congrArg Prod.snd hq₁
      have h2x : p₂.1 = q.1 := by simpa using congrArg Prod.fst hq₂
      have h2y : p₂.2 = q.2 := by simpa using congrArg Prod.snd hq₂
      have hx : p₂.1 = p₁.1 + (c - a) := by linarith
      have hy : p₂.2 = p₁.2 + (d - b) := by linarith
      rw [hx, hy] at hp₂
      nlinarith
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, hP₂, hP₃, isoTrans,
        FoliationIso.apply, Int.cast_one, one_mul] at hp₁ hp₂ hq₁ hq₂
      have h1x : p₁.1 + (c - a) = q.1 := by simpa using congrArg Prod.fst hq₁
      have h1y : p₁.2 + (d - b) = q.2 := by simpa using congrArg Prod.snd hq₁
      have h2x : p₂.1 + a = q.1 := by simpa using congrArg Prod.fst hq₂
      have h2y : p₂.2 + -d = q.2 := by simpa using congrArg Prod.snd hq₂
      have hx : p₂.1 = p₁.1 + (c - a) - a := by linarith
      have hy : p₂.2 = p₁.2 + (d - b) + d := by linarith
      rw [hx, hy] at hp₂
      nlinarith

private lemma exists_pow2_sandwich {a c : ℝ} (ha : 0 < a) (hac : a < c) :
    ∃ k : ℕ, 2 ^ k * a < c ∧ c ≤ 2 * (2 ^ k * a) := by
  classical
  have hex : ∃ n : ℕ, c ≤ 2 ^ n * a := by
    obtain ⟨n, hn⟩ := exists_nat_gt (c / a)
    refine ⟨n, ?_⟩
    have hpow : ∀ k : ℕ, (k : ℝ) ≤ (2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ m ih =>
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        push_cast
        rw [pow_succ]
        linarith
    have hpow_n := hpow n
    have hca : c < (n : ℝ) * a := (div_lt_iff₀ ha).mp hn
    nlinarith
  let n := Nat.find hex
  have hn_le : c ≤ 2 ^ n * a := Nat.find_spec hex
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, pow_zero, one_mul] at hn_le
    linarith
  refine ⟨n - 1, ?_, ?_⟩
  · have hlt : n - 1 < n := by omega
    exact lt_of_not_ge (Nat.find_min hex hlt)
  · have heq : 2 * ((2 : ℝ) ^ (n - 1) * a) = (2 : ℝ) ^ n * a := by
      have : n = (n - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    linarith

private lemma rect_equidecomp_of_area_eq_lt (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (harea : a * b = c * d) (hac : a < c) :
    Equidecomp true (openRect 0 0 a b) (openRect 0 0 c d) := by
  rcases exists_pow2_sandwich ha hac with ⟨k, hlt, hle⟩
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have h1 := rect_pow2_scale a b ha hb k
  have harea' : (2 ^ k * a) * (b / 2 ^ k) = c * d := by
    calc (2 ^ k * a) * (b / 2 ^ k) = a * b := by field_simp
      _ = c * d := harea
  have h2 := rect_staircase (2 ^ k * a) (b / 2 ^ k) c d (by positivity) (by positivity) hc hd
    harea' hlt hle
  exact equidecomp_trans true _ _ _ h1 h2

private lemma rect_equidecomp_of_area_eq (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (harea : a * b = c * d) :
    Equidecomp true (openRect 0 0 a b) (openRect 0 0 c d) := by
  rcases lt_trichotomy a c with hac | rfl | hca
  · exact rect_equidecomp_of_area_eq_lt a b c d ha hb hc hd harea hac
  · have hbd : b = d := mul_left_cancel₀ (ne_of_gt ha) harea
    rw [hbd]
    exact equidecomp_rect_translate_to 0 0 0 0 a d
  · exact equidecomp_symm true _ _
      (rect_equidecomp_of_area_eq_lt c d a b hc hd ha hb harea.symm hca)

/-! ### Section 5: Finite disjoint union of horizontal rectangles -/

private lemma finite_rect_union_reduce :
    ∀ (n : ℕ) (x y a b : Fin n → ℝ),
      (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      (∀ i j, i ≠ j → Disjoint (openRect (x i) (y i) (a i) (b i))
                               (openRect (x j) (y j) (a j) (b j))) →
      Equidecomp true
        (⋃ i : Fin n, openRect (x i) (y i) (a i) (b i))
        (openRect 0 0 (∑ i : Fin n, a i * b i) 1)
  | 0, x, y, a, b, _, _, _ => by
    have hL : (⋃ i : Fin 0, openRect (x i) (y i) (a i) (b i)) = ∅ := by simp
    have hR : openRect 0 0 (∑ i : Fin 0, a i * b i) 1 = ∅ := by
      ext p
      simp only [Finset.univ_eq_empty, Finset.sum_empty, openRect, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false]
      intro ⟨h1, h2, _, _⟩; linarith
    rw [hL, hR]
    exact equidecomp_empty
  | n + 1, x, y, a, b, ha, hb, hdisj => by
    let x' : Fin n → ℝ := fun i => x i.castSucc
    let y' : Fin n → ℝ := fun i => y i.castSucc
    let a' : Fin n → ℝ := fun i => a i.castSucc
    let b' : Fin n → ℝ := fun i => b i.castSucc
    have ih := finite_rect_union_reduce n x' y' a' b'
      (fun i => ha i.castSucc) (fun i => hb i.castSucc)
      (fun i j hij => hdisj i.castSucc j.castSucc (by intro h; exact hij (Fin.castSucc_injective n h)))
    let S := ∑ i : Fin n, a' i * b' i
    let A := a (Fin.last n) * b (Fin.last n)
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => le_of_lt (mul_pos (ha _) (hb _))
    have hA : 0 < A := mul_pos (ha _) (hb _)
    have hlast : Equidecomp true (openRect (x (Fin.last n)) (y (Fin.last n))
        (a (Fin.last n)) (b (Fin.last n))) (openRect S 0 A 1) := by
      have h1 := equidecomp_rect_translate (x (Fin.last n)) (y (Fin.last n))
        (a (Fin.last n)) (b (Fin.last n))
      have h2 := rect_equidecomp_of_area_eq (a (Fin.last n)) (b (Fin.last n)) A 1
        (ha _) (hb _) hA one_pos (by ring)
      have h3 := equidecomp_rect_translate_to 0 0 S 0 A 1
      exact equidecomp_trans true _ _ _ (equidecomp_trans true _ _ _ h1 h2) h3
    have hUeq : (⋃ i : Fin (n + 1), openRect (x i) (y i) (a i) (b i)) =
        (⋃ i : Fin n, openRect (x' i) (y' i) (a' i) (b' i)) ∪
        openRect (x (Fin.last n)) (y (Fin.last n)) (a (Fin.last n)) (b (Fin.last n)) := by
      ext p
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        revert hi
        refine Fin.lastCases ?_ ?_ i
        · intro hi; exact Or.inr hi
        · intro j hj; exact Or.inl ⟨j, hj⟩
      · rintro (⟨j, hj⟩ | hlastm)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last n, hlastm⟩
    have hSum : (∑ i : Fin (n + 1), a i * b i) = S + A := Fin.sum_univ_castSucc _
    have hDisjSrc : Disjoint (⋃ i : Fin n, openRect (x' i) (y' i) (a' i) (b' i))
        (openRect (x (Fin.last n)) (y (Fin.last n)) (a (Fin.last n)) (b (Fin.last n))) := by
      rw [Set.disjoint_left]
      intro p hp1 hp2
      simp only [Set.mem_iUnion] at hp1
      rcases hp1 with ⟨j, hj⟩
      exact Set.disjoint_left.mp (hdisj j.castSucc (Fin.last n) (Fin.castSucc_lt_last j).ne) hj hp2
    have hDisjTgt : Disjoint (openRect 0 0 S 1) (openRect S 0 A 1) := by
      rw [Set.disjoint_left]
      intro p hp1 hp2
      simp only [openRect, Set.mem_ofPred_eq] at hp1 hp2
      linarith
    rw [hUeq, hSum]
    exact equidecomp_trans true _ (openRect 0 0 S 1 ∪ openRect S 0 A 1) _
      (equidecomp_disjUnion true ih hlast hDisjSrc hDisjTgt)
      (equidecomp_rect_split_x S A 1 hS (le_of_lt hA))

/-! ### Section 6: Hadwiger–Glur reduction for horizontal-base triangles -/

private def openPara (b h s : ℝ) : Set (ℝ × ℝ) :=
  { p | 0 < p.2 ∧ p.2 < h ∧ s * p.2 < h * p.1 ∧ h * p.1 < b * h + s * p.2 }

private lemma tri_to_para (b h x₀ : ℝ) (hb : 0 < b) (hh : 0 < h) :
    Equidecomp false (openTri b h x₀) (openPara b (h / 2) (x₀ / 2)) := by
  let P₁ : PolyPiece :=
    [⟨0, -1, 0⟩, ⟨0, 1, h / 2⟩, ⟨-h, x₀, 0⟩, ⟨h, b - x₀, b * h⟩]
  let P₂ : PolyPiece :=
    [⟨0, -1, -(h / 2)⟩, ⟨0, 1, h⟩, ⟨-h, x₀, 0⟩, ⟨h, b - x₀, b * h⟩]
  have hP₁ : ∀ p : ℝ × ℝ, p ∈ P₁.set ↔
      0 < p.2 ∧ p.2 < h / 2 ∧ x₀ * p.2 < h * p.1 ∧ h * p.1 + (b - x₀) * p.2 < b * h := by
    intro p
    simp only [P₁, PolyPiece.set, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hP₂ : ∀ p : ℝ × ℝ, p ∈ P₂.set ↔
      h / 2 < p.2 ∧ p.2 < h ∧ x₀ * p.2 < h * p.1 ∧ h * p.1 + (b - x₀) * p.2 < b * h := by
    intro p
    simp only [P₂, PolyPiece.set, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  let cutLine : Line := ⟨h, b - x₀, b * h, Or.inl (ne_of_gt hh)⟩
  refine ⟨[(P₁, isoId), (P₂, isoHalfTurn (b + x₀) h)], [hLine (h / 2), cutLine], ?_, ?_, ?_, ?_, ?_⟩
  · intro hc; cases hc
  · intro p hp
    have hpy : p.2 ≠ h / 2 := by
      have := hp (hLine (h / 2)) (by simp); dsimp [hLine] at this; intro heq; apply this; linarith
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      hP₁, hP₂, openTri, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases lt_or_gt_of_ne hpy with hlt | hgt
      · exact Or.inl ⟨h1, hlt, h3, h4⟩
      · exact Or.inr ⟨hgt, h2, h3, h4⟩
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h1, by linarith, h3, h4⟩
      · exact ⟨by linarith, h2, h3, h4⟩
  · intro i j hi hj hij p _ hpi hpj
    simp only [List.length_cons, List.length_nil] at hi hj
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, hP₁, hP₂] at hpi hpj; linarith
  · intro q hq
    have hqcut : h * q.1 + (b - x₀) * q.2 ≠ b * h := by
      have := hq cutLine (by simp); dsimp [cutLine] at this; exact this
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      hP₁, hP₂, isoId, isoHalfTurn, FoliationIso.apply, Int.cast_one, Int.cast_neg, one_mul,
      neg_mul, add_zero, exists_eq_right, openPara, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases lt_or_gt_of_ne hqcut with hlt | hgt
      · exact Or.inl ⟨h1, h2, by linarith, hlt⟩
      · refine Or.inr ⟨(b + x₀ - q.1, h - q.2), ⟨by linarith, by linarith, ?_, ?_⟩,
          by ext <;> dsimp <;> ring⟩
        · nlinarith
        · nlinarith
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩)
      · exact ⟨h1, h2, by linarith, by nlinarith⟩
      · exact ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩
  · intro i j hi hj hij q _ ⟨p₁, hp₁, hq₁⟩ ⟨p₂, hp₂, hq₂⟩
    simp only [List.length_cons, List.length_nil] at hi hj
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, hP₁, hP₂, isoId, isoHalfTurn,
        FoliationIso.apply, Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero] at hp₁ hp₂ hq₁ hq₂
      have h1x : p₁.1 = q.1 := by simpa using congrArg Prod.fst hq₁
      have h1y : p₁.2 = q.2 := by simpa using congrArg Prod.snd hq₁
      have h2x : -p₂.1 + (b + x₀) = q.1 := by simpa using congrArg Prod.fst hq₂
      have h2y : -p₂.2 + h = q.2 := by simpa using congrArg Prod.snd hq₂
      have hx : p₁.1 = -p₂.1 + (b + x₀) := by linarith
      have hy : p₁.2 = -p₂.2 + h := by linarith
      rw [hx, hy] at hp₁
      nlinarith
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, hP₁, hP₂, isoId, isoHalfTurn,
        FoliationIso.apply, Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero] at hp₁ hp₂ hq₁ hq₂
      have h1x : -p₁.1 + (b + x₀) = q.1 := by simpa using congrArg Prod.fst hq₁
      have h1y : -p₁.2 + h = q.2 := by simpa using congrArg Prod.snd hq₁
      have h2x : p₂.1 = q.1 := by simpa using congrArg Prod.fst hq₂
      have h2y : p₂.2 = q.2 := by simpa using congrArg Prod.snd hq₂
      have hx : p₂.1 = -p₁.1 + (b + x₀) := by linarith
      have hy : p₂.2 = -p₁.2 + h := by linarith
      rw [hx, hy] at hp₂
      nlinarith

private lemma para_shift_sub (b h s : ℝ) (hb : 0 < b) (hh : 0 < h) :
    Equidecomp true (openPara b h s) (openPara b h (s - b)) := by
  let P₁ : PolyPiece :=
    [⟨0, -1, 0⟩, ⟨0, 1, h⟩, ⟨-h, s, 0⟩, ⟨h, -(s - b), b * h⟩]
  let P₂ : PolyPiece :=
    [⟨0, -1, 0⟩, ⟨0, 1, h⟩, ⟨-h, s - b, -(b * h)⟩, ⟨h, -s, b * h⟩]
  have hP₁ : ∀ p : ℝ × ℝ, p ∈ P₁.set ↔
      0 < p.2 ∧ p.2 < h ∧ s * p.2 < h * p.1 ∧ h * p.1 < b * h + (s - b) * p.2 := by
    intro p
    simp only [P₁, PolyPiece.set, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hP₂ : ∀ p : ℝ × ℝ, p ∈ P₂.set ↔
      0 < p.2 ∧ p.2 < h ∧ b * h + (s - b) * p.2 < h * p.1 ∧ h * p.1 < b * h + s * p.2 := by
    intro p
    simp only [P₂, PolyPiece.set, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  let L₁ : Line := ⟨h, -(s - b), b * h, Or.inl (ne_of_gt hh)⟩
  let L₂ : Line := ⟨h, -s, 0, Or.inl (ne_of_gt hh)⟩
  refine ⟨[(P₁, isoId), (P₂, isoTrans (-b) 0)], [L₁, L₂], ?_, ?_, ?_, ?_, ?_⟩
  · intro _ pg hpg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpg
    rcases hpg with rfl | rfl <;> rfl
  · intro p hp
    have hpL1 : h * p.1 ≠ b * h + (s - b) * p.2 := by
      have := hp L₁ (by simp); dsimp [L₁] at this; intro heq; apply this; linarith
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      hP₁, hP₂, openPara, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases lt_or_gt_of_ne hpL1 with hlt | hgt
      · exact Or.inl ⟨h1, h2, h3, hlt⟩
      · exact Or.inr ⟨h1, h2, hgt, h4⟩
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h1, h2, h3, by nlinarith⟩
      · exact ⟨h1, h2, by nlinarith, h4⟩
  · intro i j hi hj hij p _ hpi hpj
    simp only [List.length_cons, List.length_nil] at hi hj
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, hP₁, hP₂] at hpi hpj; linarith
  · intro q hq
    have hqL2 : h * q.1 ≠ s * q.2 := by
      have := hq L₂ (by simp); dsimp [L₂] at this; intro heq; apply this; linarith
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      hP₁, hP₂, isoId, isoTrans, FoliationIso.apply, Int.cast_one, one_mul, add_zero,
      exists_eq_right, openPara, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases lt_or_gt_of_ne hqL2 with hlt | hgt
      · refine Or.inr ⟨(q.1 + b, q.2), ⟨h1, h2, ?_, ?_⟩, Prod.ext (by dsimp; ring) rfl⟩
        · nlinarith
        · nlinarith
      · exact Or.inl ⟨h1, h2, hgt, h4⟩
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩)
      · exact ⟨h1, h2, by nlinarith, h4⟩
      · exact ⟨h1, h2, by nlinarith, by nlinarith⟩
  · intro i j hi hj hij q _ ⟨p₁, hp₁, hq₁⟩ ⟨p₂, hp₂, hq₂⟩
    simp only [List.length_cons, List.length_nil] at hi hj
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, hP₁, hP₂, isoId, isoTrans,
        FoliationIso.apply, Int.cast_one, one_mul, add_zero] at hp₁ hp₂ hq₁ hq₂
      have h1x : p₁.1 = q.1 := by simpa using congrArg Prod.fst hq₁
      have h1y : p₁.2 = q.2 := by simpa using congrArg Prod.snd hq₁
      have h2x : p₂.1 + -b = q.1 := by simpa using congrArg Prod.fst hq₂
      have h2y : p₂.2 = q.2 := by simpa using congrArg Prod.snd hq₂
      have hx : p₁.1 = p₂.1 - b := by linarith
      have hy : p₁.2 = p₂.2 := by linarith
      rw [hx, hy] at hp₁
      nlinarith
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, hP₁, hP₂, isoId, isoTrans,
        FoliationIso.apply, Int.cast_one, one_mul, add_zero] at hp₁ hp₂ hq₁ hq₂
      have h1x : p₁.1 + -b = q.1 := by simpa using congrArg Prod.fst hq₁
      have h1y : p₁.2 = q.2 := by simpa using congrArg Prod.snd hq₁
      have h2x : p₂.1 = q.1 := by simpa using congrArg Prod.fst hq₂
      have h2y : p₂.2 = q.2 := by simpa using congrArg Prod.snd hq₂
      have hx : p₂.1 = p₁.1 - b := by linarith
      have hy : p₂.2 = p₁.2 := by linarith
      rw [hx, hy] at hp₂
      nlinarith

private lemma para_shift_nat (b h s : ℝ) (hb : 0 < b) (hh : 0 < h) (n : ℕ) :
    Equidecomp true (openPara b h s) (openPara b h (s - (n : ℝ) * b)) := by
  induction n generalizing s with
  | zero =>
    have h0 : s - (0 : ℕ) * b = s := by ring
    rw [h0]
    exact equidecomp_trans true _ (openPara b h (s - b)) _
      (para_shift_sub b h s hb hh) (equidecomp_symm true _ _ (para_shift_sub b h s hb hh))
  | succ k ih =>
    have h1 := para_shift_sub b h s hb hh
    have h2 := ih (s - b)
    have heq : s - b - (k : ℝ) * b = s - ((k + 1 : ℕ) : ℝ) * b := by push_cast; ring
    rw [heq] at h2
    exact equidecomp_trans true _ _ _ h1 h2

private lemma para_shift_int (b h s : ℝ) (hb : 0 < b) (hh : 0 < h) (k : ℤ) :
    Equidecomp true (openPara b h s) (openPara b h (s - (k : ℝ) * b)) := by
  cases k with
  | ofNat n =>
    simpa using para_shift_nat b h s hb hh n
  | negSucc n =>
    have h1 := para_shift_nat b h (s + ((n + 1 : ℕ) : ℝ) * b) hb hh (n + 1)
    have heq1 : s + ((n + 1 : ℕ) : ℝ) * b - ((n + 1 : ℕ) : ℝ) * b = s := by ring
    have heq2 : s - ((Int.negSucc n : ℤ) : ℝ) * b = s + ((n + 1 : ℕ) : ℝ) * b := by
      simp only [Int.cast_negSucc]; push_cast; ring
    rw [heq1] at h1
    rw [heq2]
    exact equidecomp_symm true _ _ h1

private lemma para_to_rect_unit (b h s : ℝ) (_hb : 0 < b) (hh : 0 < h) (hs0 : 0 ≤ s) (hsb : s ≤ b) :
    Equidecomp true (openPara b h s) (openRect 0 0 b h) := by
  let P₁ : PolyPiece :=
    [⟨0, -1, 0⟩, ⟨0, 1, h⟩, ⟨-h, s, 0⟩, ⟨1, 0, b⟩]
  let P₂ : PolyPiece :=
    [⟨0, -1, 0⟩, ⟨0, 1, h⟩, ⟨-1, 0, -b⟩, ⟨h, -s, b * h⟩]
  have hP₁ : ∀ p : ℝ × ℝ, p ∈ P₁.set ↔
      0 < p.2 ∧ p.2 < h ∧ s * p.2 < h * p.1 ∧ p.1 < b := by
    intro p
    simp only [P₁, PolyPiece.set, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hP₂ : ∀ p : ℝ × ℝ, p ∈ P₂.set ↔
      0 < p.2 ∧ p.2 < h ∧ b < p.1 ∧ h * p.1 < b * h + s * p.2 := by
    intro p
    simp only [P₂, PolyPiece.set, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  let Ldiag : Line := ⟨h, -s, 0, Or.inl (ne_of_gt hh)⟩
  refine ⟨[(P₁, isoId), (P₂, isoTrans (-b) 0)], [vLine b, Ldiag], ?_, ?_, ?_, ?_, ?_⟩
  · intro _ pg hpg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpg
    rcases hpg with rfl | rfl <;> rfl
  · intro p hp
    have hpx : p.1 ≠ b := by
      have := hp (vLine b) (by simp); dsimp [vLine] at this; intro heq; apply this; linarith
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      hP₁, hP₂, openPara, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases lt_or_gt_of_ne hpx with hlt | hgt
      · exact Or.inl ⟨h1, h2, h3, hlt⟩
      · exact Or.inr ⟨h1, h2, hgt, h4⟩
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h1, h2, h3, by nlinarith⟩
      · exact ⟨h1, h2, by nlinarith, h4⟩
  · intro i j hi hj hij p _ hpi hpj
    simp only [List.length_cons, List.length_nil] at hi hj
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, hP₁, hP₂] at hpi hpj; linarith
  · intro q hq
    have hqd : h * q.1 ≠ s * q.2 := by
      have := hq Ldiag (by simp); dsimp [Ldiag] at this; intro heq; apply this; linarith
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      hP₁, hP₂, isoId, isoTrans, FoliationIso.apply, Int.cast_one, one_mul, add_zero,
      exists_eq_right, openRect, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases lt_or_gt_of_ne hqd with hlt | hgt
      · refine Or.inr ⟨(q.1 + b, q.2), ⟨h3, by linarith, by linarith, by nlinarith⟩,
          Prod.ext (by dsimp; ring) rfl⟩
      · exact Or.inl ⟨h3, by linarith, hgt, by linarith⟩
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩)
      · exact ⟨by nlinarith, by linarith, h1, by linarith⟩
      · exact ⟨by linarith, by nlinarith, h1, by linarith⟩
  · intro i j hi hj hij q _ ⟨p₁, hp₁, hq₁⟩ ⟨p₂, hp₂, hq₂⟩
    simp only [List.length_cons, List.length_nil] at hi hj
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, hP₁, hP₂, isoId, isoTrans,
        FoliationIso.apply, Int.cast_one, one_mul, add_zero] at hp₁ hp₂ hq₁ hq₂
      have h1x : p₁.1 = q.1 := by simpa using congrArg Prod.fst hq₁
      have h1y : p₁.2 = q.2 := by simpa using congrArg Prod.snd hq₁
      have h2x : p₂.1 + -b = q.1 := by simpa using congrArg Prod.fst hq₂
      have h2y : p₂.2 = q.2 := by simpa using congrArg Prod.snd hq₂
      have hx : p₁.1 = p₂.1 - b := by linarith
      have hy : p₁.2 = p₂.2 := by linarith
      rw [hx, hy] at hp₁
      nlinarith
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, hP₁, hP₂, isoId, isoTrans,
        FoliationIso.apply, Int.cast_one, one_mul, add_zero] at hp₁ hp₂ hq₁ hq₂
      have h1x : p₁.1 + -b = q.1 := by simpa using congrArg Prod.fst hq₁
      have h1y : p₁.2 = q.2 := by simpa using congrArg Prod.snd hq₁
      have h2x : p₂.1 = q.1 := by simpa using congrArg Prod.fst hq₂
      have h2y : p₂.2 = q.2 := by simpa using congrArg Prod.snd hq₂
      have hx : p₂.1 = p₁.1 - b := by linarith
      have hy : p₂.2 = p₁.2 := by linarith
      rw [hx, hy] at hp₂
      nlinarith

private lemma tri_to_rect (b h x₀ : ℝ) (hb : 0 < b) (hh : 0 < h) :
    Equidecomp false (openTri b h x₀) (openRect 0 0 b (h / 2)) := by
  have hh2 : 0 < h / 2 := half_pos hh
  let s := x₀ / 2
  let k : ℤ := ⌊s / b⌋
  have hk_le : (k : ℝ) ≤ s / b := Int.floor_le (s / b)
  have hk_gt : s / b < (k : ℝ) + 1 := Int.lt_floor_add_one (s / b)
  have hs0 : 0 ≤ s - (k : ℝ) * b := by
    have : (k : ℝ) * b ≤ s := (le_div_iff₀ hb).mp hk_le
    linarith
  have hsb : s - (k : ℝ) * b ≤ b := by
    have : s < ((k : ℝ) + 1) * b := (div_lt_iff₀ hb).mp hk_gt
    linarith
  have h1 := tri_to_para b h x₀ hb hh
  have h2 := equidecomp_mono _ _ (para_shift_int b (h / 2) s hb hh2 k)
  have h3 := equidecomp_mono _ _ (para_to_rect_unit b (h / 2) (s - (k : ℝ) * b) hb hh2 hs0 hsb)
  exact equidecomp_trans false _ _ _ (equidecomp_trans false _ _ _ h1 h2) h3

private lemma tri_to_tri (b₁ h₁ x₁ b₂ h₂ x₂ : ℝ)
    (hb₁ : 0 < b₁) (hh₁ : 0 < h₁) (hb₂ : 0 < b₂) (hh₂ : 0 < h₂)
    (harea : b₁ * h₁ = b₂ * h₂) :
    Equidecomp false (openTri b₁ h₁ x₁) (openTri b₂ h₂ x₂) := by
  have h1 := tri_to_rect b₁ h₁ x₁ hb₁ hh₁
  have h2 := equidecomp_mono _ _
    (rect_equidecomp_of_area_eq b₁ (h₁ / 2) b₂ (h₂ / 2) hb₁ (half_pos hh₁) hb₂ (half_pos hh₂)
      (by linarith))
  have h3 := equidecomp_symm false _ _ (tri_to_rect b₂ h₂ x₂ hb₂ hh₂)
  exact equidecomp_trans false _ _ _ (equidecomp_trans false _ _ _ h1 h2) h3

private lemma irrational_height_ratio_instance :
    Equidecomp true (openRect 0 0 1 1) (openRect 0 0 (Real.sqrt 2) (1 / Real.sqrt 2)) := by
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  exact rect_equidecomp_of_area_eq 1 1 (Real.sqrt 2) (1 / Real.sqrt 2)
    one_pos one_pos hs (one_div_pos.mpr hs) (by field_simp)

end OMA.P_mo_404393

theorem OMA.solution : type_of% @OMA.S_mo_404393.main :=
  ⟨OMA.P_mo_404393.equidecomp_symm,
   OMA.P_mo_404393.equidecomp_trans,
   OMA.P_mo_404393.equidecomp_mono,
   OMA.P_mo_404393.rect_equidecomp_of_area_eq,
   OMA.P_mo_404393.finite_rect_union_reduce,
   OMA.P_mo_404393.tri_to_rect,
   OMA.P_mo_404393.tri_to_tri,
   OMA.P_mo_404393.irrational_height_ratio_instance⟩
