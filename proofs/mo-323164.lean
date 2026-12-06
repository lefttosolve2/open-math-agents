import OMAStatements.S_mo_323164
import Mathlib

/-!
# Proof for mo-323164: Separated-block oscillator in Langton's Ant

For a single block `singleInit : State Bool` starting at `(0, 0)` and `(1, 2)` facing north
(`heading = 3`), all visited cells during the 44-step cycle lie in a 20-cell set `visited0`
which is disjoint from its `(4, 0)`-translate `translate 1 '' visited0` and satisfies
`-2 ≤ p.1 ≤ 3` for all `p ∈ visited0`. Consequently, distinct blocks `i ≠ j` in `initial n`
never occupy or flip the same cell, so `run t (initial n)` decomposes cleanly as the disjoint
union of `translateAnt i.val` applied to `run t singleInit`. The exact period `44` and global
disjointness follow from finite verification of the computable single-block trajectory.
-/

namespace OMA.P_mo_323164

open OMA.S_mo_323164
open scoped symmDiff

/-- Computable representation of a single-block state using `List Cell` for black cells. -/
structure CState where
  a0 : Ant
  a1 : Ant
  black : List Cell
  deriving DecidableEq

def cInit : CState :=
  ⟨blockAnt false, blockAnt true, []⟩

def cstep (s : CState) : CState :=
  let occ : List Cell := [s.a0.cell, s.a1.cell]
  let a0' := advance (s.a0.cell ∈ s.black) s.a0
  let a1' := advance (s.a1.cell ∈ s.black) s.a1
  let black' := (s.black.filter (fun c => decide (c ∉ occ))) ++
    (occ.filter (fun c => decide (c ∉ s.black)))
  ⟨a0', a1', black'⟩

def cTraceList : ℕ → CState → List CState
  | 0, s => [s]
  | k + 1, s => s :: cTraceList k (cstep s)

def cStateAt : ℕ → CState → CState
  | 0, s => s
  | k + 1, s => cStateAt k (cstep s)

lemma cStateAt_succ (k : ℕ) (s : CState) : cStateAt (k + 1) s = cstep (cStateAt k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (cstep s)

def toState (s : CState) : State Bool :=
  ⟨fun b => if b then s.a1 else s.a0, s.black.toFinset⟩

def singleInit : State Bool :=
  toState cInit

lemma singleInit_eq : singleInit = ⟨blockAnt, ∅⟩ := by
  have hfun : (fun b : Bool => if b then blockAnt true else blockAnt false) = blockAnt := by
    funext b
    cases b <;> rfl
  exact congrArg (fun a => State.mk a ∅) hfun

lemma toState_cstep (s : CState) : toState (cstep s) = step (toState s) := by
  change State.mk _ _ = State.mk _ _
  congr 1
  · funext b
    cases b <;> simp [cstep, toState]
  · ext x
    simp [cstep, toState, occupied, Finset.mem_symmDiff]
    tauto

lemma run_singleInit_eq (t : ℕ) : run t singleInit = toState (cStateAt t cInit) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [run, Function.iterate_succ_apply', ← run, ih, cStateAt_succ, toState_cstep]

def cTrace44 : List CState :=
  cTraceList 43 cInit

lemma cStateAt_mem_cTrace44 (t : ℕ) (ht : t < 44) : cStateAt t cInit ∈ cTrace44 := by
  have hgen : ∀ k s i, i ≤ k → cStateAt i s ∈ cTraceList k s := by
    intro k
    induction k with
    | zero =>
        intro s i hi
        obtain rfl : i = 0 := Nat.le_zero.mp hi
        exact List.mem_singleton_self _
    | succ k ih =>
        intro s i hi
        cases i with
        | zero => exact List.mem_cons_self
        | succ i => exact List.mem_cons_of_mem _ (ih (cstep s) i (Nat.le_of_succ_le_succ hi))
  exact hgen 43 cInit t (Nat.lt_succ_iff.mp ht)

lemma cStateAt_44_eq : cStateAt 44 cInit = cInit := by
  decide

lemma single_period : run 44 singleInit = singleInit := by
  rw [run_singleInit_eq, cStateAt_44_eq]
  rfl

lemma run_mod_44 (t : ℕ) : run t singleInit = run (t % 44) singleInit := by
  have hadd : ∀ q r : ℕ, run (44 * q + r) singleInit = run r singleInit := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
        rw [Nat.mul_succ, add_assoc, add_comm 44 r, ← add_assoc]
        change (step^[44 * q + r + 44]) singleInit = run r singleInit
        rw [Function.iterate_add_apply]
        change run (44 * q + r) (run 44 singleInit) = run r singleInit
        rw [single_period]
        exact ih
  conv_lhs => rw [← Nat.div_add_mod t 44]
  exact hadd (t / 44) (t % 44)

def cells20 : List Cell :=
  [(-2, -1), (-2, 0), (-1, -1), (-1, 0), (-1, 1),
   (0, -1), (0, 0), (0, 1), (0, 2), (0, 3),
   (1, 0), (1, 1), (1, 2), (1, 3), (1, 4),
   (2, 2), (2, 3), (2, 4), (3, 3), (3, 4)]

def visited0 : Finset Cell :=
  cells20.toFinset

lemma cTrace_cells_mem :
    ∀ s ∈ cTrace44, s.a0.cell ∈ cells20 ∧ s.a1.cell ∈ cells20 := by
  decide

lemma single_cell_mem_visited0 (t : ℕ) (b : Bool) :
    ((run t singleInit).ants b).cell ∈ visited0 := by
  rw [run_mod_44 t, run_singleInit_eq]
  have hs := cTrace_cells_mem _ (cStateAt_mem_cTrace44 (t % 44) (Nat.mod_lt t (by norm_num)))
  rw [visited0, List.mem_toFinset]
  cases b
  · exact hs.1
  · exact hs.2

lemma single_black_subset_visited0 (t : ℕ) :
    (run t singleInit).black ⊆ visited0 := by
  rw [run_mod_44 t]
  have hmod : t % 44 < 44 := Nat.mod_lt t (by norm_num)
  suffices h : ∀ k : ℕ, k ≤ 44 → (run k singleInit).black ⊆ visited0 from h _ hmod.le
  intro k hk
  induction k with
  | zero =>
      simp [run, singleInit, toState, cInit]
  | succ k ih =>
      have hk_lt : k < 44 := hk
      have ihk := ih hk_lt.le
      have hstep : run (k + 1) singleInit = step (run k singleInit) :=
        Function.iterate_succ_apply' step k singleInit
      rw [hstep]
      intro x hx
      change x ∈ (run k singleInit).black ∆ occupied (run k singleInit) at hx
      rcases Finset.mem_symmDiff.mp hx with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact ihk h1
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h2
        exact single_cell_mem_visited0 k b

lemma cells20_x_bounds :
    ∀ p ∈ cells20, -2 ≤ p.1 ∧ p.1 ≤ 3 := by
  decide

lemma visited0_x_bounds (p : Cell) (hp : p ∈ visited0) : -2 ≤ p.1 ∧ p.1 ≤ 3 :=
  cells20_x_bounds p (List.mem_toFinset.mp hp)

lemma cells20_disjoint_shift1 :
    ∀ p ∈ cells20, ∀ q ∈ cells20, S_mo_323164.translate 1 q ≠ p := by
  decide

lemma cTrace_not_same_lt :
    ∀ t : Fin 44, 0 < t.val →
      let s := cStateAt t.val cInit
      s.black ≠ [] ∨ ¬ ((s.a0 = blockAnt false ∨ s.a0 = blockAnt true) ∧
        (s.a1 = blockAnt false ∨ s.a1 = blockAnt true) ∧
        (blockAnt false = s.a0 ∨ blockAnt false = s.a1) ∧
        (blockAnt true = s.a0 ∨ blockAnt true = s.a1)) := by
  decide

lemma single_not_same_lt (t : ℕ) (ht0 : 0 < t) (ht44 : t < 44) :
    ¬ sameConfiguration (run t singleInit) singleInit := by
  rw [run_singleInit_eq]
  intro ⟨hbl, himg⟩
  have hdec := cTrace_not_same_lt ⟨t, ht44⟩ ht0
  dsimp only at hdec
  rcases hdec with hbl_ne | hants_ne
  · apply hbl_ne
    cases hb : (cStateAt t cInit).black with
    | nil => rfl
    | cons x xs =>
        have hx : x ∈ (toState (cStateAt t cInit)).black := by simp [toState, hb]
        rw [hbl] at hx
        simp [singleInit, toState, cInit] at hx
  · apply hants_ne
    have hmem : ∀ a : Ant, a ∈ Finset.univ.image (toState (cStateAt t cInit)).ants ↔
        a ∈ Finset.univ.image singleInit.ants := fun a => by rw [himg]
    have ha0 : (cStateAt t cInit).a0 = blockAnt false ∨ (cStateAt t cInit).a0 = blockAnt true := by
      have h := (hmem (cStateAt t cInit).a0).mp (Finset.mem_image.mpr ⟨false, Finset.mem_univ _, rfl⟩)
      simp [singleInit, toState, cInit] at h
      tauto
    have ha1 : (cStateAt t cInit).a1 = blockAnt false ∨ (cStateAt t cInit).a1 = blockAnt true := by
      have h := (hmem (cStateAt t cInit).a1).mp (Finset.mem_image.mpr ⟨true, Finset.mem_univ _, rfl⟩)
      simp [singleInit, toState, cInit] at h
      tauto
    have hf : blockAnt false = (cStateAt t cInit).a0 ∨ blockAnt false = (cStateAt t cInit).a1 := by
      have h := (hmem (blockAnt false)).mpr (Finset.mem_image.mpr ⟨false, Finset.mem_univ _, rfl⟩)
      simp [toState] at h
      tauto
    have ht : blockAnt true = (cStateAt t cInit).a0 ∨ blockAnt true = (cStateAt t cInit).a1 := by
      have h := (hmem (blockAnt true)).mpr (Finset.mem_image.mpr ⟨true, Finset.mem_univ _, rfl⟩)
      simp [toState] at h
      tauto
    exact ⟨ha0, ha1, hf, ht⟩

lemma translate_inj (i : ℕ) : Function.Injective (S_mo_323164.translate i) := by
  intro p q hpq
  ext <;> simp only [S_mo_323164.translate, Prod.mk.injEq] at hpq <;> omega

lemma translateAnt_inj (i : ℕ) : Function.Injective (translateAnt i) := by
  rintro ⟨c1, h1⟩ ⟨c2, h2⟩ hab
  simp only [translateAnt, Ant.mk.injEq] at hab
  exact congrArg₂ Ant.mk (translate_inj i hab.1) hab.2

lemma translate_add (i : ℕ) (p d : Cell) :
    S_mo_323164.translate i (p.1 + d.1, p.2 + d.2) =
      ((S_mo_323164.translate i p).1 + d.1, (S_mo_323164.translate i p).2 + d.2) := by
  simp only [S_mo_323164.translate, Prod.mk.injEq]
  exact ⟨by ring, trivial⟩

lemma advance_translateAnt (black : Bool) (i : ℕ) (a : Ant) :
    advance black (translateAnt i a) = translateAnt i (advance black a) := by
  simp only [advance, translateAnt, Ant.mk.injEq]
  exact ⟨(translate_add i a.cell _).symm, trivial⟩

lemma visited0_translate_disjoint {i j : ℕ} (hij : i ≠ j) {p q : Cell}
    (hp : p ∈ visited0) (hq : q ∈ visited0) :
    S_mo_323164.translate i p ≠ S_mo_323164.translate j q := by
  wlog hlt : i < j generalizing i j p q
  · have hji : j < i := lt_of_le_of_ne (Nat.le_of_not_lt hlt) hij.symm
    exact fun h => this hij.symm hq hp hji h.symm
  have hp_bd := visited0_x_bounds p hp
  have hq_bd := visited0_x_bounds q hq
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with h1 | h2
  · have hj : j = i + 1 := h1.symm
    subst hj
    intro heq
    have hshift : S_mo_323164.translate 1 q = p := by
      have h1 : (S_mo_323164.translate 1 q).1 = p.1 := by
        have hx := congr_arg Prod.fst heq
        simp only [S_mo_323164.translate] at hx ⊢
        omega
      have h2 : (S_mo_323164.translate 1 q).2 = p.2 := (congr_arg Prod.snd heq).symm
      exact Prod.ext h1 h2
    exact cells20_disjoint_shift1 p (List.mem_toFinset.mp hp) q (List.mem_toFinset.mp hq) hshift
  · intro heq
    have hx : p.1 + 4 * (i : ℤ) = q.1 + 4 * (j : ℤ) := congr_arg Prod.fst heq
    omega

lemma run_initial (n t : ℕ) :
    (run t (initial n)).ants = (fun p => translateAnt p.1.val ((run t singleInit).ants p.2)) ∧
    (run t (initial n)).black =
      Finset.univ.biUnion (fun i : Fin n => (run t singleInit).black.image (S_mo_323164.translate i.val)) := by
  induction t with
  | zero =>
      refine ⟨?_, ?_⟩
      · funext ⟨i, b⟩
        cases b <;> rfl
      · ext x
        simp [run, initial, singleInit, toState, cInit]
  | succ t ih =>
      rcases ih with ⟨ih_ants, ih_black⟩
      have step_eq : ∀ s : State (Fin n × Bool), run (t + 1) s = step (run t s) := fun s =>
        Function.iterate_succ_apply' step t s
      have step0_eq : run (t + 1) singleInit = step (run t singleInit) :=
        Function.iterate_succ_apply' step t singleInit
      rw [step_eq, step0_eq]
      have hmem_black : ∀ (i : Fin n) (b : Bool),
          (((run t (initial n)).ants (i, b)).cell ∈ (run t (initial n)).black) ↔
            (((run t singleInit).ants b).cell ∈ (run t singleInit).black) := by
        intro i b
        rw [ih_ants, ih_black, Finset.mem_biUnion]
        constructor
        · rintro ⟨j, -, hj⟩
          rw [Finset.mem_image] at hj
          rcases hj with ⟨c, hc, hceq⟩
          have hc_vis : c ∈ visited0 := single_black_subset_visited0 t hc
          have hb_vis : ((run t singleInit).ants b).cell ∈ visited0 := single_cell_mem_visited0 t b
          change S_mo_323164.translate j.val c =
            S_mo_323164.translate i.val ((run t singleInit).ants b).cell at hceq
          have hij : j.val = i.val := by
            by_contra hne
            exact visited0_translate_disjoint hne hc_vis hb_vis hceq
          have hc_eq : c = ((run t singleInit).ants b).cell :=
            translate_inj i.val (by simpa [hij] using hceq)
          rwa [← hc_eq]
        · intro hb
          refine ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨_, hb, rfl⟩⟩
      refine ⟨?_, ?_⟩
      · funext ⟨i, b⟩
        change advance (decide (((run t (initial n)).ants (i, b)).cell ∈ (run t (initial n)).black))
            ((run t (initial n)).ants (i, b)) =
          translateAnt i.val
            (advance (decide (((run t singleInit).ants b).cell ∈ (run t singleInit).black))
              ((run t singleInit).ants b))
        have hdec : decide (((run t (initial n)).ants (i, b)).cell ∈ (run t (initial n)).black) =
            decide (((run t singleInit).ants b).cell ∈ (run t singleInit).black) :=
          decide_eq_decide.mpr (hmem_black i b)
        rw [hdec, ih_ants, advance_translateAnt]
      · change (run t (initial n)).black ∆ occupied (run t (initial n)) =
          Finset.univ.biUnion fun i : Fin n =>
            ((run t singleInit).black ∆ occupied (run t singleInit)).image (S_mo_323164.translate i.val)
        have hocc : occupied (run t (initial n)) =
            Finset.univ.biUnion fun i : Fin n =>
              (occupied (run t singleInit)).image (S_mo_323164.translate i.val) := by
          ext x
          simp only [occupied, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨i, b⟩, rfl⟩
            exact ⟨i, ((run t singleInit).ants b).cell, ⟨b, rfl⟩, by rw [ih_ants]; rfl⟩
          · rintro ⟨i, c, ⟨b, rfl⟩, rfl⟩
            exact ⟨(i, b), by rw [ih_ants]; rfl⟩
        rw [ih_black, hocc]
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro (⟨⟨i, c, hc, rfl⟩, hnot⟩ | ⟨⟨i, c, hc, rfl⟩, hnot⟩)
          · refine ⟨i, c, Or.inl ⟨hc, fun hc_occ => hnot ⟨i, c, hc_occ, rfl⟩⟩, rfl⟩
          · refine ⟨i, c, Or.inr ⟨hc, fun hc_bl => hnot ⟨i, c, hc_bl, rfl⟩⟩, rfl⟩
        · rintro ⟨i, c, ⟨hc_bl, hc_nocc⟩ | ⟨hc_occ, hc_nbl⟩, rfl⟩
          · left
            refine ⟨⟨i, c, hc_bl, rfl⟩, ?_⟩
            rintro ⟨j, c', hc', hceq⟩
            by_cases hij : j = i
            · subst hij
              exact hc_nocc (translate_inj j.val hceq ▸ hc')
            · obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hc'
              rw [← hb] at hceq
              exact visited0_translate_disjoint (Fin.val_injective.ne hij)
                (single_cell_mem_visited0 t b) (single_black_subset_visited0 t hc_bl) hceq
          · right
            refine ⟨⟨i, c, hc_occ, rfl⟩, ?_⟩
            rintro ⟨j, c', hc', hceq⟩
            by_cases hij : j = i
            · subst hij
              exact hc_nbl (translate_inj j.val hceq ▸ hc')
            · obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hc_occ
              rw [← hb] at hceq
              exact visited0_translate_disjoint (Fin.val_injective.ne hij)
                (single_black_subset_visited0 t hc') (single_cell_mem_visited0 t b) hceq

end OMA.P_mo_323164

theorem OMA.solution : type_of% @OMA.S_mo_323164.main := by
  intro n hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let i0 : Fin n := ⟨0, hn⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨by norm_num, ?_⟩
    rcases OMA.P_mo_323164.run_initial n 44 with ⟨hants, hblack⟩
    rw [OMA.P_mo_323164.single_period, OMA.P_mo_323164.singleInit_eq] at hants hblack
    refine ⟨?_, ?_⟩
    · rw [hblack]
      ext x
      simp [OMA.S_mo_323164.initial]
    · ext a
      rw [hants]
      simp [OMA.S_mo_323164.initial]
  · intro t ⟨ht_pos, hsame⟩
    by_contra hlt
    have ht_lt : t < 44 := lt_of_not_ge hlt
    apply OMA.P_mo_323164.single_not_same_lt t ht_pos ht_lt
    rcases OMA.P_mo_323164.run_initial n t with ⟨hants, hblack⟩
    refine ⟨?_, ?_⟩
    · ext c
      rw [OMA.P_mo_323164.singleInit_eq]
      simp only [Finset.notMem_empty, iff_false]
      intro hc
      have hmem : OMA.S_mo_323164.translate i0.val c ∈
          (OMA.S_mo_323164.run t (OMA.S_mo_323164.initial n)).black := by
        rw [hblack]
        exact Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ i0, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩
      rw [hsame.1] at hmem
      simp [OMA.S_mo_323164.initial] at hmem
    · ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨b, rfl⟩
        have hmem : OMA.S_mo_323164.translateAnt i0.val
              ((OMA.S_mo_323164.run t OMA.P_mo_323164.singleInit).ants b) ∈
            Finset.univ.image (OMA.S_mo_323164.run t (OMA.S_mo_323164.initial n)).ants := by
          rw [hants]
          exact Finset.mem_image.mpr ⟨(i0, b), Finset.mem_univ _, rfl⟩
        rw [hsame.2, Finset.mem_image] at hmem
        rcases hmem with ⟨⟨j, b'⟩, -, hjb⟩
        have hcell : OMA.S_mo_323164.translate j.val (OMA.S_mo_323164.blockAnt b').cell =
            OMA.S_mo_323164.translate i0.val
              ((OMA.S_mo_323164.run t OMA.P_mo_323164.singleInit).ants b).cell :=
          congr_arg OMA.S_mo_323164.Ant.cell hjb
        have hj : j = i0 := by
          by_contra hne
          exact OMA.P_mo_323164.visited0_translate_disjoint (Fin.val_injective.ne hne)
            (OMA.P_mo_323164.single_cell_mem_visited0 0 b')
            (OMA.P_mo_323164.single_cell_mem_visited0 t b) hcell
        subst hj
        refine ⟨b', ?_⟩
        rw [OMA.P_mo_323164.singleInit_eq]
        exact OMA.P_mo_323164.translateAnt_inj i0.val hjb
      · rintro ⟨b', rfl⟩
        have hmem : OMA.S_mo_323164.translateAnt i0.val (OMA.P_mo_323164.singleInit.ants b') ∈
            Finset.univ.image (OMA.S_mo_323164.initial n).ants := by
          rw [OMA.P_mo_323164.singleInit_eq]
          exact Finset.mem_image.mpr ⟨(i0, b'), Finset.mem_univ _, rfl⟩
        rw [← hsame.2, Finset.mem_image] at hmem
        rcases hmem with ⟨⟨j, b⟩, -, hjb⟩
        rw [hants] at hjb
        have hcell : OMA.S_mo_323164.translate j.val
              ((OMA.S_mo_323164.run t OMA.P_mo_323164.singleInit).ants b).cell =
            OMA.S_mo_323164.translate i0.val (OMA.P_mo_323164.singleInit.ants b').cell :=
          congr_arg OMA.S_mo_323164.Ant.cell hjb
        have hcell0 : OMA.S_mo_323164.translate j.val
              ((OMA.S_mo_323164.run t OMA.P_mo_323164.singleInit).ants b).cell =
            OMA.S_mo_323164.translate i0.val (OMA.S_mo_323164.blockAnt b').cell := by
          rwa [OMA.P_mo_323164.singleInit_eq] at hcell
        have hj : j = i0 := by
          by_contra hne
          exact OMA.P_mo_323164.visited0_translate_disjoint (Fin.val_injective.ne hne)
            (OMA.P_mo_323164.single_cell_mem_visited0 t b)
            (OMA.P_mo_323164.single_cell_mem_visited0 0 b') hcell0
        subst hj
        exact ⟨b, OMA.P_mo_323164.translateAnt_inj i0.val hjb⟩
  · intro i j hij a b t u
    rw [(OMA.P_mo_323164.run_initial n t).1, (OMA.P_mo_323164.run_initial n u).1]
    exact OMA.P_mo_323164.visited0_translate_disjoint (Fin.val_injective.ne hij)
      (OMA.P_mo_323164.single_cell_mem_visited0 t a)
      (OMA.P_mo_323164.single_cell_mem_visited0 u b)
