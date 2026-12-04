import OMAStatements.S_mo_323164
import Mathlib

namespace OMA.P_mo_323164
open OMA.S_mo_323164
open scoped symmDiff

/-- Local model of one block: the two ants and the black cells they produce. -/
abbrev Loc := Ant × Ant × Finset Cell

def lstep (L : Loc) : Loc :=
  (advance (decide (L.1.cell ∈ L.2.2)) L.1, advance (decide (L.2.1.cell ∈ L.2.2)) L.2.1,
    L.2.2 ∆ ({L.1.cell, L.2.1.cell} : Finset Cell))

def L0 : Loc := (⟨(0, 0), 3⟩, ⟨(1, 2), 3⟩, ∅)

def sel (b : Bool) (L : Loc) : Ant := if b then L.2.1 else L.1

/-- A region containing everything one block ever touches; its translates by multiples
of four columns are pairwise disjoint. -/
def R (c : Cell) : Prop := -2 ≤ c.1 ∧ c.1 ≤ 3 ∧ (c.1 ≤ -1 → c.2 ≤ 1) ∧ (2 ≤ c.1 → 2 ≤ c.2)

instance (c : Cell) : Decidable (R c) := by unfold R; infer_instance

def inv (L : Loc) : Prop := R L.1.cell ∧ R L.2.1.cell ∧ ∀ c ∈ L.2.2, R c

instance (L : Loc) : Decidable (inv L) := by unfold inv; infer_instance

def Lrun : ℕ → Loc
  | 0 => L0
  | t + 1 => lstep (Lrun t)

theorem Lrun_eq (t : ℕ) : Lrun t = lstep^[t] L0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem P44' : Lrun 44 = L0 := by decide +kernel

theorem INV' : ∀ t, t < 44 → inv (Lrun t) := by decide +kernel

theorem NE' : ∀ t, t < 44 → 0 < t →
    ¬ ((Lrun t).2.2 = ∅ ∧ ({(Lrun t).1, (Lrun t).2.1} : Finset Ant) = {L0.1, L0.2.1}) := by
  decide +kernel

theorem P44 : lstep^[44] L0 = L0 := by rw [← Lrun_eq]; exact P44'

theorem iter_mod (t : ℕ) : lstep^[t] L0 = lstep^[t % 44] L0 := by
  conv_lhs => rw [← Nat.mod_add_div t 44]
  rw [Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed P44]

theorem inv_all (t : ℕ) : inv (lstep^[t] L0) := by
  rw [iter_mod, ← Lrun_eq]
  exact INV' _ (Nat.mod_lt _ (by norm_num))

theorem Uq {x y : Cell} (hx : R x) (hy : R y) {i j : ℕ} (h : translate i x = translate j y) :
    i = j ∧ x = y := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only [S_mo_323164.translate, Prod.mk.injEq] at h
  simp only [R] at hx hy
  obtain ⟨h1, h2⟩ := h
  have hij : i = j := by omega
  subst hij
  refine ⟨rfl, ?_⟩
  simp only [Prod.mk.injEq]
  omega

theorem advance_translate (b : Bool) (i : ℕ) (a : Ant) :
    advance b (translateAnt i a) = translateAnt i (advance b a) := by
  unfold advance translateAnt S_mo_323164.translate
  simp only [Ant.mk.injEq, Prod.mk.injEq, and_true]
  ring

theorem translateAnt_inj {a a' : Ant} (ha : R a.cell) (ha' : R a'.cell) {i j : ℕ}
    (h : translateAnt i a = translateAnt j a') : i = j ∧ a = a' := by
  obtain ⟨c, hd⟩ := a
  obtain ⟨c', hd'⟩ := a'
  simp only [translateAnt, Ant.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hU : i = j ∧ c = c' := Uq ha ha' h1
  obtain ⟨hij, hc⟩ := hU
  exact ⟨hij, by rw [hc, h2]⟩

theorem sel_L0 (b : Bool) : sel b L0 = blockAnt b := by cases b <;> rfl

theorem inv_sel {L : Loc} (h : inv L) (b : Bool) : R (sel b L).cell := by
  cases b
  · exact h.1
  · exact h.2.1

theorem sel_lstep (b : Bool) (L : Loc) :
    sel b (lstep L) = advance (decide ((sel b L).cell ∈ L.2.2)) (sel b L) := by
  cases b <;> rfl

/-- The union of the translates of a finite set by `4 * i` columns, `i < n`. -/
def spread (n : ℕ) (X : Finset Cell) : Finset Cell :=
  Finset.univ.biUnion (fun i : Fin n => X.image (translate i.val))

theorem mem_spread {n : ℕ} {X : Finset Cell} {c : Cell} :
    c ∈ spread n X ↔ ∃ i : Fin n, ∃ x ∈ X, translate i.val x = c := by
  simp only [spread, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]

theorem spread_empty (n : ℕ) : spread n (∅ : Finset Cell) = ∅ := by
  ext c
  simp [mem_spread]

theorem spread_eq_empty {n : ℕ} (hn : 0 < n) {X : Finset Cell} (h : spread n X = ∅) :
    X = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem] at h ⊢
  intro c hc
  exact h (translate 0 c) (mem_spread.mpr ⟨⟨0, hn⟩, c, hc, rfl⟩)

theorem mem_spread_translate {n : ℕ} {X : Finset Cell} (hX : ∀ c ∈ X, R c) (i : Fin n)
    {c : Cell} (hc : R c) : translate i.val c ∈ spread n X ↔ c ∈ X := by
  rw [mem_spread]
  constructor
  · rintro ⟨j, x, hx, h⟩
    have hxc := (Uq (hX x hx) hc h).2
    rw [← hxc]
    exact hx
  · intro h
    exact ⟨i, c, h, rfl⟩

theorem spread_symmDiff {n : ℕ} {X Y : Finset Cell} (hX : ∀ c ∈ X, R c) (hY : ∀ c ∈ Y, R c) :
    spread n X ∆ spread n Y = spread n (X ∆ Y) := by
  ext c
  simp only [Finset.mem_symmDiff, mem_spread]
  constructor
  · rintro (⟨⟨i, x, hx, rfl⟩, h2⟩ | ⟨⟨i, y, hy, rfl⟩, h2⟩)
    · exact ⟨i, x, Or.inl ⟨hx, fun hxY => h2 ⟨i, x, hxY, rfl⟩⟩, rfl⟩
    · exact ⟨i, y, Or.inr ⟨hy, fun hyX => h2 ⟨i, y, hyX, rfl⟩⟩, rfl⟩
  · rintro ⟨i, x, (⟨hx, hxY⟩ | ⟨hx, hxX⟩), rfl⟩
    · refine Or.inl ⟨⟨i, x, hx, rfl⟩, ?_⟩
      rintro ⟨j, y, hy, h⟩
      have hyx := (Uq (hY y hy) (hX x hx) h).2
      exact hxY (hyx ▸ hy)
    · refine Or.inr ⟨⟨i, x, hx, rfl⟩, ?_⟩
      rintro ⟨j, y, hy, h⟩
      have hyx := (Uq (hX y hy) (hY x hx) h).2
      exact hxX (hyx ▸ hy)

theorem occupied_eq {n : ℕ} (S : State (Fin n × Bool)) (L : Loc)
    (ha : ∀ p : Fin n × Bool, S.ants p = translateAnt p.1.val (sel p.2 L)) :
    occupied S = spread n ({L.1.cell, L.2.1.cell} : Finset Cell) := by
  ext c
  simp only [occupied, mem_spread, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, ha]
  constructor
  · rintro ⟨⟨i, b⟩, rfl⟩
    cases b
    · exact ⟨i, L.1.cell, Or.inl rfl, rfl⟩
    · exact ⟨i, L.2.1.cell, Or.inr rfl, rfl⟩
  · rintro ⟨i, x, (rfl | rfl), rfl⟩
    · exact ⟨(i, false), rfl⟩
    · exact ⟨(i, true), rfl⟩

/-- The colony is the disjoint union of translated copies of the one-block model. -/
theorem EMB (n t : ℕ) :
    (∀ p : Fin n × Bool,
      (run t (initial n)).ants p = translateAnt p.1.val (sel p.2 (lstep^[t] L0))) ∧
    (run t (initial n)).black = spread n (lstep^[t] L0).2.2 := by
  induction t with
  | zero =>
    refine ⟨fun p => ?_, ?_⟩
    · show translateAnt p.1.val (blockAnt p.2) = translateAnt p.1.val (sel p.2 L0)
      rw [sel_L0]
    · show (∅ : Finset Cell) = spread n (∅ : Finset Cell)
      rw [spread_empty]
  | succ t ih =>
    obtain ⟨iha, ihb⟩ := ih
    have hinv := inv_all t
    have hrun : run (t + 1) (initial n) = step (run t (initial n)) := by
      unfold run
      rw [Function.iterate_succ_apply']
    rw [hrun, Function.iterate_succ_apply']
    generalize run t (initial n) = S at iha ihb ⊢
    generalize lstep^[t] L0 = L at iha ihb hinv ⊢
    refine ⟨fun p => ?_, ?_⟩
    · obtain ⟨i, b⟩ := p
      have ha : S.ants (i, b) = translateAnt i.val (sel b L) := iha (i, b)
      have hmem : ((translateAnt i.val (sel b L)).cell ∈ spread n L.2.2) ↔
          ((sel b L).cell ∈ L.2.2) :=
        mem_spread_translate hinv.2.2 i (inv_sel hinv b)
      show advance (decide ((S.ants (i, b)).cell ∈ S.black)) (S.ants (i, b)) =
        translateAnt i.val (sel b (lstep L))
      rw [ha, ihb, sel_lstep, ← advance_translate, decide_eq_decide.mpr hmem]
    · show S.black ∆ occupied S = spread n (L.2.2 ∆ {L.1.cell, L.2.1.cell})
      rw [occupied_eq S L iha, ihb, spread_symmDiff hinv.2.2 ?_]
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact hinv.1
      · exact hinv.2.1

theorem partB (n : ℕ) (i j : Fin n) (hij : i ≠ j) (a b : Bool) (t u : ℕ) :
    ((run t (initial n)).ants (i, a)).cell ≠ ((run u (initial n)).ants (j, b)).cell := by
  intro h
  rw [(EMB n t).1 (i, a), (EMB n u).1 (j, b)] at h
  have h' : translate i.val (sel a (lstep^[t] L0)).cell =
      translate j.val (sel b (lstep^[u] L0)).cell := h
  exact hij (Fin.ext (Uq (inv_sel (inv_all t) a) (inv_sel (inv_all u) b) h').1)

theorem initial_ants (n : ℕ) (p : Fin n × Bool) :
    (initial n).ants p = translateAnt p.1.val (sel p.2 L0) := by
  show translateAnt p.1.val (blockAnt p.2) = translateAnt p.1.val (sel p.2 L0)
  rw [sel_L0]

theorem partA_mem (n : ℕ) : sameConfiguration (run 44 (initial n)) (initial n) := by
  obtain ⟨ha, hb⟩ := EMB n 44
  rw [P44] at ha hb
  constructor
  · rw [hb]
    exact spread_empty n
  · have hf : (run 44 (initial n)).ants = (initial n).ants := by
      funext p
      rw [ha, initial_ants]
    rw [hf]

theorem ants_subset {n : ℕ} (hn : 0 < n) {S S' : State (Fin n × Bool)} {L L' : Loc}
    (hL : inv L) (hL' : inv L')
    (ha : ∀ p : Fin n × Bool, S.ants p = translateAnt p.1.val (sel p.2 L))
    (ha' : ∀ p : Fin n × Bool, S'.ants p = translateAnt p.1.val (sel p.2 L'))
    (h : Finset.univ.image S.ants ⊆ Finset.univ.image S'.ants) (b : Bool) :
    ∃ b', sel b L = sel b' L' := by
  have hmem : S.ants (⟨0, hn⟩, b) ∈ Finset.univ.image S'.ants :=
    h (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw [Finset.mem_image] at hmem
  obtain ⟨⟨j, b'⟩, -, hj⟩ := hmem
  rw [ha, ha'] at hj
  exact ⟨b', ((translateAnt_inj (inv_sel hL' b') (inv_sel hL b) hj).2).symm⟩

theorem pair_subset (M M' : Loc) (h : ∀ b, ∃ b', sel b M = sel b' M') :
    ({M.1, M.2.1} : Finset Ant) ⊆ {M'.1, M'.2.1} := by
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
  rcases ha with rfl | rfl
  · obtain ⟨b', hb'⟩ := h false
    cases b'
    · exact Or.inl hb'
    · exact Or.inr hb'
  · obtain ⟨b', hb'⟩ := h true
    cases b'
    · exact Or.inl hb'
    · exact Or.inr hb'

theorem partA_lower (n : ℕ) (hn : 0 < n) (t : ℕ) (ht : 0 < t)
    (h : sameConfiguration (run t (initial n)) (initial n)) : 44 ≤ t := by
  by_contra hge
  have hlt : t < 44 := by omega
  obtain ⟨ha, hb⟩ := EMB n t
  obtain ⟨hblack, hants⟩ := h
  have hinv := inv_all t
  have hinv0 : inv L0 := inv_all 0
  have hE : (lstep^[t] L0).2.2 = ∅ := by
    apply spread_eq_empty hn
    rw [← hb, hblack]
    rfl
  have hP : ({(lstep^[t] L0).1, (lstep^[t] L0).2.1} : Finset Ant) = {L0.1, L0.2.1} :=
    Finset.Subset.antisymm
      (pair_subset _ _
        (ants_subset hn hinv hinv0 ha (initial_ants n) (Finset.subset_of_eq hants)))
      (pair_subset _ _
        (ants_subset hn hinv0 hinv (initial_ants n) ha (Finset.subset_of_eq hants.symm)))
  have hne := NE' t hlt ht
  rw [Lrun_eq] at hne
  exact hne ⟨hE, hP⟩

end OMA.P_mo_323164

theorem OMA.solution : type_of% @OMA.S_mo_323164.main := by
  intro n hn
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ⟨by norm_num, OMA.P_mo_323164.partA_mem n⟩
  · intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    exact OMA.P_mo_323164.partA_lower n hn t ht1 ht2
  · intro i j hij a b t u
    exact OMA.P_mo_323164.partB n i j hij a b t u
