import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-!
Standalone proof of `OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H2_R1.H1`:
simultaneous multi-partite Ramsey theorem for 3-uniform and 2-uniform colorings,
together with the Erdos (1964) complete T-partite supersaturation lemma.
-/

namespace H2R1H1

noncomputable section

open Finset BigOperators

/- ### Section 1: Finite Ramsey and Multi-Partite Ramsey -/

section Ramsey

lemma ramsey1 {κ : Type*} [Fintype κ] [Nonempty κ] (k : ℕ) :
    ∃ N : ℕ, ∀ (S : Finset ℕ), N ≤ S.card →
      ∀ (f : ℕ → κ), ∃ c : κ, ∃ T ⊆ S, k ≤ T.card ∧ ∀ x ∈ T, f x = c := by
  classical
  refine ⟨Fintype.card κ * k + 1, fun S hS f => ?_⟩
  by_contra h
  push Not at h
  have hle : ∀ c : κ, (S.filter (fun x => f x = c)).card ≤ k := by
    intro c
    by_contra hgt
    push Not at hgt
    obtain ⟨x, hx, hfx⟩ := h c (S.filter (fun x => f x = c)) (Finset.filter_subset _ _)
      (Nat.le_of_lt hgt)
    exact hfx (Finset.mem_filter.mp hx).2
  have hsum : S.card = ∑ c : κ, (S.filter (fun x => f x = c)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (f x))
  have hbound : S.card ≤ Fintype.card κ * k := by
    calc S.card = ∑ c : κ, (S.filter (fun x => f x = c)).card := hsum
      _ ≤ ∑ _c : κ, k := Finset.sum_le_sum (fun c _ => hle c)
      _ = Fintype.card κ * k := by simp [Finset.sum_const]
  omega

private lemma ramsey2_step {κ : Type*} [Fintype κ] [Nonempty κ] :
    ∀ r : ℕ, ∃ N : ℕ, ∀ (S : Finset ℕ), N ≤ S.card →
      ∀ (f : ℕ → ℕ → κ),
        ∃ (v : Fin r → ℕ) (col : Fin r → κ),
          StrictMono v ∧ (∀ i, v i ∈ S) ∧
          (∀ i j : Fin r, i < j → f (v i) (v j) = col i)
  | 0 =>
    ⟨0, fun _ _ _ => ⟨Fin.elim0, Fin.elim0,
      by intro i; exact i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  | r + 1 => by
    obtain ⟨Nr, hNr⟩ := ramsey2_step (κ := κ) r
    obtain ⟨M, hM⟩ := ramsey1 (κ := κ) Nr
    refine ⟨M + 1, fun S hS f => ?_⟩
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let x := S.min' hSne
    have hxS : x ∈ S := Finset.min'_mem S hSne
    have hcard_erase : M ≤ (S.erase x).card := by
      rw [Finset.card_erase_of_mem hxS]
      omega
    obtain ⟨c0, T', hT'sub, hT'card, hT'col⟩ := hM (S.erase x) hcard_erase (fun y => f x y)
    obtain ⟨v', col', hv'mono, hv'mem, hv'col⟩ := hNr T' hT'card f
    refine ⟨Fin.cons x v', Fin.cons c0 col', ?_, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij; exact absurd hij (lt_irrefl 0)
        · intro _
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hmem : v' j' ∈ S.erase x := hT'sub (hv'mem j')
          have hne : v' j' ≠ x := (Finset.mem_erase.mp hmem).1
          have hle : x ≤ v' j' := Finset.min'_le S (v' j') (Finset.mem_erase.mp hmem).2
          exact lt_of_le_of_ne hle (Ne.symm hne)
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij; simp at hij
        · intro hij
          simp only [Fin.cons_succ]
          exact hv'mono (Fin.succ_lt_succ_iff.mp hij)
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · simpa using hxS
      · simpa using Finset.erase_subset x S (hT'sub (hv'mem i'))
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij; exact absurd hij (lt_irrefl 0)
        · intro _
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact hT'col (v' j') (hv'mem j')
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij; simp at hij
        · intro hij
          simp only [Fin.cons_succ]
          exact hv'col i' j' (Fin.succ_lt_succ_iff.mp hij)

lemma ramsey2 {κ : Type*} [Fintype κ] [Nonempty κ] (k : ℕ) :
    ∃ N : ℕ, ∀ (S : Finset ℕ), N ≤ S.card →
      ∀ (f : ℕ → ℕ → κ),
        ∃ c : κ, ∃ T ⊆ S, k ≤ T.card ∧ ∀ x ∈ T, ∀ y ∈ T, x < y → f x y = c := by
  classical
  obtain ⟨r, hr⟩ := ramsey1 (κ := κ) k
  obtain ⟨N, hN⟩ := ramsey2_step (κ := κ) r
  refine ⟨N, fun S hS f => ?_⟩
  obtain ⟨v, col, hvmono, hvmem, hvcol⟩ := hN S hS f
  let g : ℕ → κ := fun i => if h : i < r then col ⟨i, h⟩ else Classical.arbitrary κ
  have hrcard : r ≤ (Finset.range r).card := by simp
  obtain ⟨c, I, hIsub, hIcard, hIcol⟩ := hr (Finset.range r) hrcard g
  let v' : ℕ → ℕ := fun i => if h : i < r then v ⟨i, h⟩ else 0
  let T := I.image v'
  refine ⟨c, T, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
    have hir : i < r := Finset.mem_range.mp (hIsub hiI)
    simp only [v', dif_pos hir]
    exact hvmem ⟨i, hir⟩
  · have hinj : Set.InjOn v' (I : Set ℕ) := by
      intro i hi j hj hij
      have hir : i < r := Finset.mem_range.mp (hIsub hi)
      have hjr : j < r := Finset.mem_range.mp (hIsub hj)
      simp only [v', dif_pos hir, dif_pos hjr] at hij
      exact congr_arg Fin.val (hvmono.injective hij)
    rw [Finset.card_image_of_injOn hinj]
    exact hIcard
  · intro x hx y hy hxy
    obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp hy
    have hir : i < r := Finset.mem_range.mp (hIsub hiI)
    have hjr : j < r := Finset.mem_range.mp (hIsub hjI)
    simp only [v', dif_pos hir, dif_pos hjr] at hxy ⊢
    have hij : (⟨i, hir⟩ : Fin r) < ⟨j, hjr⟩ := hvmono.lt_iff_lt.mp hxy
    rw [hvcol ⟨i, hir⟩ ⟨j, hjr⟩ hij]
    have hgi := hIcol i hiI
    simp only [g, dif_pos hir] at hgi
    exact hgi

private lemma ramsey3_step {κ : Type*} [Fintype κ] [Nonempty κ] :
    ∀ r : ℕ, ∃ N : ℕ, ∀ (S : Finset ℕ), N ≤ S.card →
      ∀ (f : ℕ → ℕ → ℕ → κ),
        ∃ (v : Fin r → ℕ) (col : Fin r → κ),
          StrictMono v ∧ (∀ i, v i ∈ S) ∧
          (∀ i j l : Fin r, i < j → j < l → f (v i) (v j) (v l) = col i)
  | 0 =>
    ⟨0, fun _ _ _ => ⟨Fin.elim0, Fin.elim0,
      by intro i; exact i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  | r + 1 => by
    obtain ⟨Nr, hNr⟩ := ramsey3_step (κ := κ) r
    obtain ⟨M, hM⟩ := ramsey2 (κ := κ) Nr
    refine ⟨M + 1, fun S hS f => ?_⟩
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let x := S.min' hSne
    have hxS : x ∈ S := Finset.min'_mem S hSne
    have hcard_erase : M ≤ (S.erase x).card := by
      rw [Finset.card_erase_of_mem hxS]
      omega
    obtain ⟨c0, T', hT'sub, hT'card, hT'col⟩ := hM (S.erase x) hcard_erase (fun y z => f x y z)
    obtain ⟨v', col', hv'mono, hv'mem, hv'col⟩ := hNr T' hT'card f
    refine ⟨Fin.cons x v', Fin.cons c0 col', ?_, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij; exact absurd hij (lt_irrefl 0)
        · intro _
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hmem : v' j' ∈ S.erase x := hT'sub (hv'mem j')
          have hne : v' j' ≠ x := (Finset.mem_erase.mp hmem).1
          have hle : x ≤ v' j' := Finset.min'_le S (v' j') (Finset.mem_erase.mp hmem).2
          exact lt_of_le_of_ne hle (Ne.symm hne)
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij; simp at hij
        · intro hij
          simp only [Fin.cons_succ]
          exact hv'mono (Fin.succ_lt_succ_iff.mp hij)
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · simpa using hxS
      · simpa using Finset.erase_subset x S (hT'sub (hv'mem i'))
    · intro i j l
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij _; exact absurd hij (lt_irrefl 0)
        · refine Fin.cases ?_ (fun l' => ?_) l
          · intro _ hjl; simp at hjl
          · intro _ hjl
            simp only [Fin.cons_zero, Fin.cons_succ]
            exact hT'col (v' j') (hv'mem j') (v' l') (hv'mem l')
              (hv'mono (Fin.succ_lt_succ_iff.mp hjl))
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij _; simp at hij
        · refine Fin.cases ?_ (fun l' => ?_) l
          · intro _ hjl; simp at hjl
          · intro hij hjl
            simp only [Fin.cons_succ]
            exact hv'col i' j' l' (Fin.succ_lt_succ_iff.mp hij) (Fin.succ_lt_succ_iff.mp hjl)

lemma ramsey3 {κ : Type*} [Fintype κ] [Nonempty κ] (k : ℕ) :
    ∃ N : ℕ, ∀ (S : Finset ℕ), N ≤ S.card →
      ∀ (f : ℕ → ℕ → ℕ → κ),
        ∃ c : κ, ∃ T ⊆ S, k ≤ T.card ∧
          ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x < y → y < z → f x y z = c := by
  classical
  obtain ⟨r, hr⟩ := ramsey1 (κ := κ) k
  obtain ⟨N, hN⟩ := ramsey3_step (κ := κ) r
  refine ⟨N, fun S hS f => ?_⟩
  obtain ⟨v, col, hvmono, hvmem, hvcol⟩ := hN S hS f
  let g : ℕ → κ := fun i => if h : i < r then col ⟨i, h⟩ else Classical.arbitrary κ
  have hrcard : r ≤ (Finset.range r).card := by simp
  obtain ⟨c, I, hIsub, hIcard, hIcol⟩ := hr (Finset.range r) hrcard g
  let v' : ℕ → ℕ := fun i => if h : i < r then v ⟨i, h⟩ else 0
  let T := I.image v'
  refine ⟨c, T, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
    have hir : i < r := Finset.mem_range.mp (hIsub hiI)
    simp only [v', dif_pos hir]
    exact hvmem ⟨i, hir⟩
  · have hinj : Set.InjOn v' (I : Set ℕ) := by
      intro i hi j hj hij
      have hir : i < r := Finset.mem_range.mp (hIsub hi)
      have hjr : j < r := Finset.mem_range.mp (hIsub hj)
      simp only [v', dif_pos hir, dif_pos hjr] at hij
      exact congr_arg Fin.val (hvmono.injective hij)
    rw [Finset.card_image_of_injOn hinj]
    exact hIcard
  · intro x hx y hy z hz hxy hyz
    obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨l, hlI, rfl⟩ := Finset.mem_image.mp hz
    have hir : i < r := Finset.mem_range.mp (hIsub hiI)
    have hjr : j < r := Finset.mem_range.mp (hIsub hjI)
    have hlr : l < r := Finset.mem_range.mp (hIsub hlI)
    simp only [v', dif_pos hir, dif_pos hjr, dif_pos hlr] at hxy hyz ⊢
    have hij : (⟨i, hir⟩ : Fin r) < ⟨j, hjr⟩ := hvmono.lt_iff_lt.mp hxy
    have hjl : (⟨j, hjr⟩ : Fin r) < ⟨l, hlr⟩ := hvmono.lt_iff_lt.mp hyz
    rw [hvcol ⟨i, hir⟩ ⟨j, hjr⟩ ⟨l, hlr⟩ hij hjl]
    have hgi := hIcol i hiI
    simp only [g, dif_pos hir] at hgi
    exact hgi

private abbrev PackCol (T C : ℕ) :=
  (Fin T → Fin C) ×
  (Fin T → Fin T → Fin C) ×
  (Fin T → Fin T → Fin C) ×
  (Fin 6 → Fin T → Fin T → Fin T → Fin C) ×
  (Fin T → Fin T → Fin C) ×
  (Fin T → Fin T → Fin C)

lemma multipartite_ramsey (T C : ℕ) (hC : 0 < C) :
    ∃ R : ℕ, 4 ≤ R ∧ ∀ m ≥ R,
      ∀ (col3 : Fin T → Fin m → Fin m → Fin m → Fin C)
        (col21 : Fin T → Fin T → Fin m → Fin m → Fin m → Fin C)
        (col111 : Fin T → Fin T → Fin T → Fin m → Fin m → Fin m → Fin C)
        (col2 : Fin T → Fin T → Fin m → Fin m → Fin C),
      ∃ (s : Fin T → Fin 4 → Fin m)
        (c3 : Fin T → Fin C)
        (c21 : Fin T → Fin T → Fin C)
        (c111 : Fin T → Fin T → Fin T → Fin C)
        (c2 : Fin T → Fin T → Fin C),
        (∀ a, StrictMono (s a)) ∧
        (∀ a (i j k : Fin 4), i < j → j < k →
          col3 a (s a i) (s a j) (s a k) = c3 a) ∧
        (∀ a b, a ≠ b → ∀ (i j k : Fin 4), i < j →
          col21 a b (s a i) (s a j) (s b k) = c21 a b) ∧
        (∀ a b c, a ≠ b → a ≠ c → b ≠ c → ∀ (i j k : Fin 4),
          col111 a b c (s a i) (s b j) (s c k) = c111 a b c) ∧
        (∀ a b (i j : Fin 4), (a ≠ b ∨ i < j) →
          col2 a b (s a i) (s b j) = c2 a b) := by
  have : Nonempty (Fin C) := ⟨⟨0, hC⟩⟩
  obtain ⟨N, hN⟩ := ramsey3 (κ := PackCol T C) (4 * T + 1)
  refine ⟨max 4 N, le_max_left 4 N, fun m hm col3 col21 col111 col2 => ?_⟩
  have hm0 : 0 < m := by omega
  have hNm : N ≤ (Finset.range m).card := by
    rw [Finset.card_range]
    exact le_trans (le_max_right 4 N) hm
  let toFin : ℕ → Fin m := fun x => if h : x < m then ⟨x, h⟩ else ⟨0, hm0⟩
  let Φ : ℕ → ℕ → ℕ → PackCol T C := fun x y z =>
    let fx := toFin x
    let fy := toFin y
    let fz := toFin z
    ( fun a => col3 a fx fy fz,
      fun a b => col21 a b fx fy fz,
      fun a b => col21 a b fy fz fx,
      fun p a b c =>
        match p.1 with
        | 0 => col111 a b c fx fy fz
        | 1 => col111 a b c fx fz fy
        | 2 => col111 a b c fy fx fz
        | 3 => col111 a b c fz fx fy
        | 4 => col111 a b c fy fz fx
        | _ => col111 a b c fz fy fx,
      fun a b => col2 a b fx fy,
      fun a b => col2 a b fy fx )
  obtain ⟨⟨p3, p21lt, p21gt, p111, p2lt, p2gt⟩, U, hUsub, hUcard, hUcol⟩ :=
    hN (Finset.range m) hNm Φ
  let e := U.orderEmbOfFin rfl
  let r : Fin (4 * T + 1) → Fin m := fun idx =>
    ⟨e ⟨idx.1, lt_of_lt_of_le idx.2 hUcard⟩,
     Finset.mem_range.mp (hUsub (U.orderEmbOfFin_mem rfl _))⟩
  have hr_mono : StrictMono r := by
    intro i j hij
    have hlt : (⟨i.1, lt_of_lt_of_le i.2 hUcard⟩ : Fin U.card) <
        ⟨j.1, lt_of_lt_of_le j.2 hUcard⟩ := Fin.lt_def.mpr (Fin.lt_def.mp hij)
    exact Fin.lt_def.mpr (e.strictMono hlt)
  have hr_mem : ∀ idx : Fin (4 * T + 1), (r idx : ℕ) ∈ U :=
    fun idx => U.orderEmbOfFin_mem rfl ⟨idx.1, lt_of_lt_of_le idx.2 hUcard⟩
  have htoFin_r : ∀ idx : Fin (4 * T + 1), toFin (r idx : ℕ) = r idx := by
    intro idx
    simp only [toFin, dif_pos (r idx).2, Fin.eta]
  have hr_col : ∀ i j k : Fin (4 * T + 1), i < j → j < k →
      Φ (r i : ℕ) (r j : ℕ) (r k : ℕ) = (p3, p21lt, p21gt, p111, p2lt, p2gt) := by
    intro i j k hij hjk
    exact hUcol (r i : ℕ) (hr_mem i) (r j : ℕ) (hr_mem j) (r k : ℕ) (hr_mem k)
      (Fin.lt_def.mp (hr_mono hij)) (Fin.lt_def.mp (hr_mono hjk))
  let mkIdx : Fin T → Fin 4 → Fin (4 * T + 1) := fun a i => ⟨4 * a.1 + i.1, by omega⟩
  let top : Fin (4 * T + 1) := ⟨4 * T, by omega⟩
  let s : Fin T → Fin 4 → Fin m := fun a i => r (mkIdx a i)
  let c3 : Fin T → Fin C := p3
  let c21 : Fin T → Fin T → Fin C := fun a b => if a < b then p21lt a b else p21gt a b
  let c111 : Fin T → Fin T → Fin T → Fin C := fun a b c =>
    if a < b then
      if b < c then p111 ⟨0, by decide⟩ a b c
      else if a < c then p111 ⟨1, by decide⟩ a b c
      else p111 ⟨4, by decide⟩ a b c
    else
      if a < c then p111 ⟨2, by decide⟩ a b c
      else if b < c then p111 ⟨3, by decide⟩ a b c
      else p111 ⟨5, by decide⟩ a b c
  let c2 : Fin T → Fin T → Fin C := fun a b => if a ≤ b then p2lt a b else p2gt a b
  refine ⟨s, c3, c21, c111, c2, ?_, ?_, ?_, ?_, ?_⟩
  · intro a i j hij
    have hij' : i.1 < j.1 := Fin.lt_def.mp hij
    exact hr_mono (Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega))
  · intro a i j k hij hjk
    have hij' : i.1 < j.1 := Fin.lt_def.mp hij
    have hjk' : j.1 < k.1 := Fin.lt_def.mp hjk
    have h := congr_arg (fun t => t.1 a)
      (hr_col (mkIdx a i) (mkIdx a j) (mkIdx a k)
        (Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega))
        (Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega)))
    simpa only [Φ, htoFin_r, s, c3] using h
  · intro a b hab i j k hij
    have hij' : i.1 < j.1 := Fin.lt_def.mp hij
    by_cases hlt : a < b
    · have hlt' : a.1 < b.1 := Fin.lt_def.mp hlt
      have h := congr_arg (fun t => t.2.1 a b)
        (hr_col (mkIdx a i) (mkIdx a j) (mkIdx b k)
          (Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega))
          (Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega)))
      simpa only [Φ, htoFin_r, s, c21, if_pos hlt] using h
    · have hgt : b.1 < a.1 := Fin.lt_def.mp (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab))
      have h := congr_arg (fun t => t.2.2.1 a b)
        (hr_col (mkIdx b k) (mkIdx a i) (mkIdx a j)
          (Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega))
          (Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega)))
      simpa only [Φ, htoFin_r, s, c21, if_neg hlt] using h
  · intro a b c hab hac hbc i j k
    by_cases h1 : a < b
    · have h1' : a.1 < b.1 := Fin.lt_def.mp h1
      by_cases h2 : b < c
      · have h2' : b.1 < c.1 := Fin.lt_def.mp h2
        have h := congr_arg (fun t => t.2.2.2.1 ⟨0, by decide⟩ a b c)
          (hr_col (mkIdx a i) (mkIdx b j) (mkIdx c k)
            (Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega))
            (Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega)))
        simpa only [Φ, htoFin_r, s, c111, if_pos h1, if_pos h2] using h
      · have hcb : c.1 < b.1 := Fin.lt_def.mp (lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hbc))
        by_cases h3 : a < c
        · have h3' : a.1 < c.1 := Fin.lt_def.mp h3
          have h := congr_arg (fun t => t.2.2.2.1 ⟨1, by decide⟩ a b c)
            (hr_col (mkIdx a i) (mkIdx c k) (mkIdx b j)
              (Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega))
              (Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega)))
          simpa only [Φ, htoFin_r, s, c111, if_pos h1, if_neg h2, if_pos h3] using h
        · have hca : c.1 < a.1 := Fin.lt_def.mp (lt_of_le_of_ne (not_lt.mp h3) (Ne.symm hac))
          have h := congr_arg (fun t => t.2.2.2.1 ⟨4, by decide⟩ a b c)
            (hr_col (mkIdx c k) (mkIdx a i) (mkIdx b j)
              (Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega))
              (Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega)))
          simpa only [Φ, htoFin_r, s, c111, if_pos h1, if_neg h2, if_neg h3] using h
    · have hba : b.1 < a.1 := Fin.lt_def.mp (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hab))
      by_cases h2 : a < c
      · have h2' : a.1 < c.1 := Fin.lt_def.mp h2
        have h := congr_arg (fun t => t.2.2.2.1 ⟨2, by decide⟩ a b c)
          (hr_col (mkIdx b j) (mkIdx a i) (mkIdx c k)
            (Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega))
            (Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega)))
        simpa only [Φ, htoFin_r, s, c111, if_neg h1, if_pos h2] using h
      · have hca : c.1 < a.1 := Fin.lt_def.mp (lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hac))
        by_cases h3 : b < c
        · have h3' : b.1 < c.1 := Fin.lt_def.mp h3
          have h := congr_arg (fun t => t.2.2.2.1 ⟨3, by decide⟩ a b c)
            (hr_col (mkIdx b j) (mkIdx c k) (mkIdx a i)
              (Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega))
              (Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega)))
          simpa only [Φ, htoFin_r, s, c111, if_neg h1, if_neg h2, if_pos h3] using h
        · have hcb : c.1 < b.1 := Fin.lt_def.mp (lt_of_le_of_ne (not_lt.mp h3) (Ne.symm hbc))
          have h := congr_arg (fun t => t.2.2.2.1 ⟨5, by decide⟩ a b c)
            (hr_col (mkIdx c k) (mkIdx b j) (mkIdx a i)
              (Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega))
              (Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega)))
          simpa only [Φ, htoFin_r, s, c111, if_neg h1, if_neg h2, if_neg h3] using h
  · intro a b i j hcond
    by_cases hle : a ≤ b
    · have hlt_idx : mkIdx a i < mkIdx b j := by
        rcases hcond with hne | hij
        · have hlt' : a.1 < b.1 := Fin.lt_def.mp (lt_of_le_of_ne hle hne)
          exact Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega)
        · have hle' : a.1 ≤ b.1 := hle
          have hij' : i.1 < j.1 := Fin.lt_def.mp hij
          exact Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega)
      have h := congr_arg (fun t => t.2.2.2.2.1 a b)
        (hr_col (mkIdx a i) (mkIdx b j) top hlt_idx
          (Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega)))
      simpa only [Φ, htoFin_r, s, c2, if_pos hle] using h
    · have hgt : b.1 < a.1 := Fin.lt_def.mp (not_le.mp hle)
      have h := congr_arg (fun t => t.2.2.2.2.2 a b)
        (hr_col (mkIdx b j) (mkIdx a i) top
          (Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega))
          (Fin.lt_def.mpr (by dsimp only [mkIdx, top]; omega)))
      simpa only [Φ, htoFin_r, s, c2, if_neg hle] using h

end Ramsey

/- ### Section 2: Erdos (1964) Supersaturation Lemma -/

section Supersaturation

private lemma choose_ge_of_ge_mul {k m R : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hmR : (R : ℝ) ≤ (δ / 2) * (m : ℝ)) (hk : δ * (m : ℝ) ≤ (k : ℝ)) :
    (δ / 2) ^ R * (m.choose R : ℝ) ≤ (k.choose R : ℝ) := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hdm : (δ / 2) * (m : ℝ) ≤ δ * (m : ℝ) := by nlinarith
  have hRfact : (0 : ℝ) < (R.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos R)
  have hk_desc : ((δ / 2) * (m : ℝ)) ^ R ≤ (k.descFactorial R : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hconst : ((δ / 2) * (m : ℝ)) ^ R =
        ∏ _i ∈ Finset.range R, ((δ / 2) * (m : ℝ)) := by
      simp [Finset.prod_const]
    rw [hconst]
    apply Finset.prod_le_prod
    · intro i _
      positivity
    · intro i hi
      have hiR : i < R := Finset.mem_range.mp hi
      have hiR_real : (i : ℝ) < (R : ℝ) := Nat.cast_lt.mpr hiR
      have hik_real : (i : ℝ) ≤ (k : ℝ) := by linarith
      have hik : i ≤ k := Nat.cast_le.mp hik_real
      rw [Nat.cast_sub hik]
      linarith
  have hm_desc : (m.descFactorial R : ℝ) ≤ (m : ℝ) ^ R := by
    exact_mod_cast Nat.descFactorial_le_pow m R
  have hkd : (k.descFactorial R : ℝ) = (R.factorial : ℝ) * (k.choose R : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k R
  have hmd : (m.descFactorial R : ℝ) = (R.factorial : ℝ) * (m.choose R : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m R
  have hmul : (R.factorial : ℝ) * ((δ / 2) ^ R * (m.choose R : ℝ)) ≤
      (R.factorial : ℝ) * (k.choose R : ℝ) := by
    calc (R.factorial : ℝ) * ((δ / 2) ^ R * (m.choose R : ℝ))
        = (δ / 2) ^ R * ((R.factorial : ℝ) * (m.choose R : ℝ)) := by ring
      _ = (δ / 2) ^ R * (m.descFactorial R : ℝ) := by rw [hmd]
      _ ≤ (δ / 2) ^ R * (m : ℝ) ^ R :=
          mul_le_mul_of_nonneg_left hm_desc (by positivity)
      _ = ((δ / 2) * (m : ℝ)) ^ R := by rw [mul_pow]
      _ ≤ (k.descFactorial R : ℝ) := hk_desc
      _ = (R.factorial : ℝ) * (k.choose R : ℝ) := hkd
  exact le_of_mul_le_mul_left hmul hRfact

open scoped Classical in
private lemma reverse_markov {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ)
    {M η : ℝ} (hM : 0 < M) (hη : 0 ≤ η) (hf : ∀ x ∈ S, f x ≤ M)
    (hsum : η * (S.card : ℝ) * M ≤ ∑ x ∈ S, f x) :
    (η / 2) * (S.card : ℝ) ≤
      ((S.filter (fun x => (η / 2) * M ≤ f x)).card : ℝ) := by
  classical
  let p : ι → Prop := fun x => (η / 2) * M ≤ f x
  let G := S.filter p
  let B := S.filter (fun x => ¬ p x)
  have hsplit : ∑ x ∈ S, f x = ∑ x ∈ G, f x + ∑ x ∈ B, f x :=
    (Finset.sum_filter_add_sum_filter_not S p f).symm
  have hG : ∑ x ∈ G, f x ≤ (G.card : ℝ) * M := by
    calc ∑ x ∈ G, f x ≤ ∑ _x ∈ G, M :=
          Finset.sum_le_sum (fun x hx => hf x (Finset.mem_filter.mp hx).1)
      _ = (G.card : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]
  have hB : ∑ x ∈ B, f x ≤ (S.card : ℝ) * ((η / 2) * M) := by
    have hB1 : ∑ x ∈ B, f x ≤ (B.card : ℝ) * ((η / 2) * M) := by
      calc ∑ x ∈ B, f x ≤ ∑ _x ∈ B, ((η / 2) * M) :=
            Finset.sum_le_sum (fun x hx => le_of_lt (not_le.mp (Finset.mem_filter.mp hx).2))
        _ = (B.card : ℝ) * ((η / 2) * M) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hBcard : (B.card : ℝ) ≤ (S.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    exact le_trans hB1 (mul_le_mul_of_nonneg_right hBcard (by positivity))
  have hcomb : (η / 2) * (S.card : ℝ) * M ≤ (G.card : ℝ) * M := by linarith
  exact le_of_mul_le_mul_right hcomb hM

lemma erdos_supersat (T R : ℕ) (_hR : 1 ≤ R) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ m0 : ℕ, ∀ m ≥ m0,
      ∀ Hbad : Finset (Fin T → Fin m),
        ε * (m : ℝ) ^ T ≤ (Hbad.card : ℝ) →
        c * ((m.choose R : ℝ) ^ T) ≤
          (((Finset.univ : Finset (Fin T → Finset (Fin m))).filter
            (fun Y => (∀ a, (Y a).card = R) ∧
              ∀ f : Fin T → Fin m, (∀ a, f a ∈ Y a) → f ∈ Hbad)).card : ℝ) := by
  induction T generalizing ε with
  | zero =>
    refine ⟨1, zero_lt_one, 0, fun m _ Hbad hHbad => ?_⟩
    have hHne : Hbad.Nonempty := by
      have hpos : (0 : ℝ) < (Hbad.card : ℝ) := by
        simp only [pow_zero, mul_one] at hHbad
        exact lt_of_lt_of_le hε hHbad
      exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
    have hAll : ∀ f : Fin 0 → Fin m, f ∈ Hbad := by
      intro f
      obtain ⟨g, hg⟩ := hHne
      have hfg : f = g := Subsingleton.elim f g
      rwa [hfg]
    have hfilt : (Finset.univ : Finset (Fin 0 → Finset (Fin m))).filter
        (fun Y => (∀ a, (Y a).card = R) ∧
          ∀ f : Fin 0 → Fin m, (∀ a, f a ∈ Y a) → f ∈ Hbad) = Finset.univ := by
      ext Y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨fun a => a.elim0, fun f _ => hAll f⟩
    rw [hfilt]
    simp
  | succ T ih =>
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := by positivity
    let η : ℝ := (ε / 2) * (δ / 2) ^ R
    have hη : 0 < η := by positivity
    obtain ⟨cT, hcT, m0T, hm0T⟩ := ih (η / 2) (by positivity)
    let m0 : ℕ := max (max m0T 1) (Nat.ceil (4 * (R : ℝ) / ε) + 1)
    refine ⟨(η / 2) * cT, by positivity, m0, fun m hm Hbad hHbad => ?_⟩
    let GoodY : ∀ k, Finset (Fin k → Fin m) → Finset (Fin k → Finset (Fin m)) :=
      fun k H => (Finset.univ : Finset (Fin k → Finset (Fin m))).filter
        (fun Y => (∀ a, (Y a).card = R) ∧ ∀ f : Fin k → Fin m, (∀ a, f a ∈ Y a) → f ∈ H)
    classical
    have hm1 : 1 ≤ m := le_trans (le_trans (le_max_right m0T 1) (le_max_left _ _)) hm
    have hmT : m0T ≤ m := le_trans (le_trans (le_max_left m0T 1) (le_max_left _ _)) hm
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmR : (R : ℝ) ≤ (δ / 2) * (m : ℝ) := by
      have hceil : (Nat.ceil (4 * (R : ℝ) / ε) : ℝ) ≤ (m : ℝ) := by
        have : Nat.ceil (4 * (R : ℝ) / ε) ≤ m :=
          le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hm)
        exact_mod_cast this
      have hle : 4 * (R : ℝ) / ε ≤ (m : ℝ) := le_trans (Nat.le_ceil _) hceil
      have hmul : 4 * (R : ℝ) ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp hle
      dsimp only [δ]
      linarith
    -- Step A: Fibers over Fin T -> Fin m
    let fib : (Fin T → Fin m) → Finset (Fin m) :=
      fun f' => Finset.univ.filter (fun x : Fin m => Fin.cons x f' ∈ Hbad)
    have hHbad_sum : (Hbad.card : ℝ) = ∑ f' : Fin T → Fin m, ((fib f').card : ℝ) := by
      have hnat : Hbad.card = ∑ f' : Fin T → Fin m, (fib f').card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Fin.tail) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl
        intro f' _
        refine (Finset.card_bij (fun x _ => Fin.cons x f') ?_ ?_ ?_).symm
        · intro x hx
          simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact Finset.mem_filter.mpr ⟨hx, by simp⟩
        · intro x1 _ x2 _ heq
          have h0 := congr_fun heq 0
          simpa only [Fin.cons_zero] using h0
        · intro f hf
          rw [Finset.mem_filter] at hf
          refine ⟨f 0, ?_, ?_⟩
          · simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hf.2, Fin.cons_self_tail]
            exact hf.1
          · rw [← hf.2, Fin.cons_self_tail]
      exact_mod_cast hnat
    have hunivT_card : ((Finset.univ : Finset (Fin T → Fin m)).card : ℝ) = (m : ℝ) ^ T := by
      simp [Finset.card_univ, Fintype.card_fin]
    -- Step B: Reverse Markov for GoodTail
    let GoodTail := (Finset.univ : Finset (Fin T → Fin m)).filter
      (fun f' => δ * (m : ℝ) ≤ ((fib f').card : ℝ))
    have hGoodTail : (ε / 2) * (m : ℝ) ^ T ≤ (GoodTail.card : ℝ) := by
      have hrm := reverse_markov (Finset.univ : Finset (Fin T → Fin m))
        (fun f' => ((fib f').card : ℝ)) hmpos (le_of_lt hε)
        (fun f' _ => by
          have hsub : fib f' ⊆ Finset.univ := Finset.filter_subset _ _
          have : (fib f').card ≤ m := by
            simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card hsub
          exact_mod_cast this)
        (by
          rw [hunivT_card, ← hHbad_sum]
          linarith [show ε * (m : ℝ) ^ T * (m : ℝ) = ε * (m : ℝ) ^ (T + 1) by ring])
      rw [hunivT_card] at hrm
      exact hrm
    -- Step C & D: Double counting over R-element subsets PR
    let PR : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard R
    have hPR_card : (PR.card : ℝ) = (m.choose R : ℝ) := by
      simp [PR, Finset.card_powersetCard, Fintype.card_fin]
    let slice : Finset (Fin m) → Finset (Fin T → Fin m) :=
      fun S0 => Finset.univ.filter (fun f' => ∀ x ∈ S0, Fin.cons x f' ∈ Hbad)
    have hdouble : ∑ S0 ∈ PR, ((slice S0).card : ℝ) =
        ∑ f' : Fin T → Fin m, (((fib f').card).choose R : ℝ) := by
      have hnat : ∑ S0 ∈ PR, (slice S0).card =
          ∑ f' : Fin T → Fin m, ((fib f').card).choose R := by
        calc ∑ S0 ∈ PR, (slice S0).card
            = ∑ S0 ∈ PR, ∑ f' : Fin T → Fin m,
                if (∀ x ∈ S0, Fin.cons x f' ∈ Hbad) then 1 else 0 := by
              apply Finset.sum_congr rfl; intro S0 _
              rw [Finset.card_filter]
          _ = ∑ f' : Fin T → Fin m, ∑ S0 ∈ PR,
                if (∀ x ∈ S0, Fin.cons x f' ∈ Hbad) then 1 else 0 := Finset.sum_comm
          _ = ∑ f' : Fin T → Fin m, ((fib f').powersetCard R).card := by
              apply Finset.sum_congr rfl; intro f' _
              rw [← Finset.card_filter]
              congr 1
              ext S0
              simp only [PR, fib, Finset.mem_filter, Finset.mem_powersetCard,
                true_and, Finset.subset_iff, Finset.mem_univ]
              tauto
          _ = ∑ f' : Fin T → Fin m, ((fib f').card).choose R := by
              simp [Finset.card_powersetCard]
      exact_mod_cast hnat
    have hsum_slice : η * (PR.card : ℝ) * (m : ℝ) ^ T ≤ ∑ S0 ∈ PR, ((slice S0).card : ℝ) := by
      rw [hdouble, hPR_card]
      calc η * (m.choose R : ℝ) * (m : ℝ) ^ T
          = ((ε / 2) * (m : ℝ) ^ T) * ((δ / 2) ^ R * (m.choose R : ℝ)) := by
            dsimp only [η]; ring
        _ ≤ (GoodTail.card : ℝ) * ((δ / 2) ^ R * (m.choose R : ℝ)) :=
            mul_le_mul_of_nonneg_right hGoodTail (by positivity)
        _ = ∑ _f' ∈ GoodTail, ((δ / 2) ^ R * (m.choose R : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ f' ∈ GoodTail, (((fib f').card).choose R : ℝ) :=
            Finset.sum_le_sum (fun f' hf' =>
              choose_ge_of_ge_mul hδ hmR (Finset.mem_filter.mp hf').2)
        _ ≤ ∑ f' : Fin T → Fin m, (((fib f').card).choose R : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Nat.cast_nonneg _)
    -- Step E: Reverse Markov for GoodS0
    let GoodS0 := PR.filter (fun S0 => (η / 2) * (m : ℝ) ^ T ≤ ((slice S0).card : ℝ))
    have hGoodS0 : (η / 2) * (m.choose R : ℝ) ≤ (GoodS0.card : ℝ) := by
      have hmTpos : (0 : ℝ) < (m : ℝ) ^ T := pow_pos hmpos T
      have hrm := reverse_markov PR (fun S0 => ((slice S0).card : ℝ)) hmTpos (le_of_lt hη)
        (fun S0 _ => by
          have : (slice S0).card ≤ (Finset.univ : Finset (Fin T → Fin m)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          rw [← hunivT_card]
          exact_mod_cast this)
        hsum_slice
      rw [hPR_card] at hrm
      exact hrm
    -- Step F: Apply IH to each slice S0 in GoodS0 and assemble Fin.cons S0 Y'
    let img : Finset (Fin m) → Finset (Fin (T + 1) → Finset (Fin m)) :=
      fun S0 => (GoodY T (slice S0)).image (fun Y' => Fin.cons S0 Y')
    have hdisj : (GoodS0 : Set (Finset (Fin m))).PairwiseDisjoint img := by
      intro S0 _ S1 _ hne
      change Disjoint (img S0) (img S1)
      rw [Finset.disjoint_left]
      intro Y hY0 hY1
      obtain ⟨Y0', _, rfl⟩ := Finset.mem_image.mp hY0
      obtain ⟨Y1', _, heq⟩ := Finset.mem_image.mp hY1
      have h0 := congr_fun heq 0
      simp only [Fin.cons_zero] at h0
      exact hne h0.symm
    have hbi_sub : GoodS0.biUnion img ⊆ GoodY (T + 1) Hbad := by
      intro Y hY
      obtain ⟨S0, hS0, hYimg⟩ := Finset.mem_biUnion.mp hY
      obtain ⟨Y', hY', rfl⟩ := Finset.mem_image.mp hYimg
      have hS0card : S0.card = R :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS0).1).2
      have hY'prop := (Finset.mem_filter.mp hY').2
      simp only [GoodY, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro a
        refine Fin.cases ?_ (fun a' => ?_) a
        · simpa using hS0card
        · simpa using hY'prop.1 a'
      · intro f hf
        have hf0 : f 0 ∈ S0 := by simpa using hf 0
        have hftail : ∀ a' : Fin T, Fin.tail f a' ∈ Y' a' := by
          intro a'
          simpa [Fin.tail] using hf a'.succ
        have hslice : Fin.tail f ∈ slice S0 := hY'prop.2 (Fin.tail f) hftail
        have hmem := (Finset.mem_filter.mp hslice).2 (f 0) hf0
        rwa [Fin.cons_self_tail] at hmem
    have hcard_img : ∀ S0 ∈ GoodS0, (img S0).card = (GoodY T (slice S0)).card := by
      intro S0 _
      apply Finset.card_image_of_injective
      intro Y1 Y2 heq
      have ht := congr_arg Fin.tail heq
      simpa only [Fin.tail_cons] using ht
    have hcount_nat : ∑ S0 ∈ GoodS0, (GoodY T (slice S0)).card ≤ (GoodY (T + 1) Hbad).card := by
      calc ∑ S0 ∈ GoodS0, (GoodY T (slice S0)).card
          = ∑ S0 ∈ GoodS0, (img S0).card :=
            Finset.sum_congr rfl (fun S0 hS0 => (hcard_img S0 hS0).symm)
        _ = (GoodS0.biUnion img).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (GoodY (T + 1) Hbad).card := Finset.card_le_card hbi_sub
    have hcount : ∑ S0 ∈ GoodS0, ((GoodY T (slice S0)).card : ℝ) ≤
        ((GoodY (T + 1) Hbad).card : ℝ) := by
      exact_mod_cast hcount_nat
    change ((η / 2) * cT) * ((m.choose R : ℝ) ^ (T + 1)) ≤ ((GoodY (T + 1) Hbad).card : ℝ)
    calc ((η / 2) * cT) * ((m.choose R : ℝ) ^ (T + 1))
        = ((η / 2) * (m.choose R : ℝ)) * (cT * ((m.choose R : ℝ) ^ T)) := by ring
      _ ≤ (GoodS0.card : ℝ) * (cT * ((m.choose R : ℝ) ^ T)) :=
          mul_le_mul_of_nonneg_right hGoodS0 (by positivity)
      _ = ∑ _S0 ∈ GoodS0, (cT * ((m.choose R : ℝ) ^ T)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ S0 ∈ GoodS0, ((GoodY T (slice S0)).card : ℝ) :=
          Finset.sum_le_sum (fun S0 hS0 => hm0T m hmT (slice S0) (Finset.mem_filter.mp hS0).2)
      _ ≤ ((GoodY (T + 1) Hbad).card : ℝ) := hcount

end Supersaturation

end

end H2R1H1

theorem OMA.solution :
    OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H2_R1.H1 :=
  ⟨H2R1H1.multipartite_ramsey, H2R1H1.erdos_supersat⟩
