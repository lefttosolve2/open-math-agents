import OMAStatements.S_mo_488800
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sets.Opens

/-!
# Disproof of MathOverflow 488800

Source: https://mathoverflow.net/questions/488800

We disprove `IProvable izfAxioms [] (.imp (.and wllpoSentence aSentence) bSentence)` by constructing
the Grayson Heyting-valued model `V^(Opens X')` of full Intuitionistic Zermelo-Fraenkel set theory
(`IZF`) over the locally connected `T_0` space `X' = (ℝ × Bool) \ {(0, true)}`, where `U ⊆ X'` is
open iff `{r : (r, false) ∈ U}` is open in `ℝ` and `(r, false) ∈ U` implies `(r, true) ∈ U` for all
`r ≠ 0`. In `V^(Opens X')`:

1. Every axiom of `IZF` (including full Separation, Collection, Replacement, and Epsilon-Induction)
   has truth value `⊤`, and intuitionistic natural deduction is sound.
2. `WLLPO` holds with truth value `⊤` because `X'` is locally connected (every binary sequence is
   locally constant).
3. `(A)` holds with truth value `⊤` because every continuous function `g : W → ℝ` representing a
   Dedekind real with `W ⊩ ¬(g ∈ ℚ)` avoids `ℚ` on the isolated points `(r, true)` (`r ≠ 0`), agrees
   on `(r, false)` by continuity, and is hence locally constant by the intermediate value theorem
   (extending across `r = 0` by continuity).
4. `(B)` fails at `(0, false)` on the global Dedekind real `x_id(r, b) = r`, which satisfies
   `¬(x_id = 0)` because `{(0, false)}` has empty interior in `X'`, while every open neighborhood of
   `(0, false)` contains both positive and negative values.
-/

namespace OMA.P_mo_488800

open OMA.S_mo_488800

/-! ### Section 1: The locally connected counterexample space `SpaceX` -/

/-- Underlying set `X' = (ℝ × Bool) \ {(0, true)}`. -/
private abbrev SpaceX := {p : ℝ × Bool // p ≠ (0, true)}

private def ptF (r : ℝ) : SpaceX :=
  ⟨(r, false), fun h => by cases h⟩

private def ptT (r : ℝ) (hr : r ≠ 0) : SpaceX :=
  ⟨(r, true), fun h => hr (congrArg Prod.fst h)⟩

private def baseSlice (U : Set SpaceX) : Set ℝ :=
  {r : ℝ | ptF r ∈ U}

private def isOpenX (U : Set SpaceX) : Prop :=
  IsOpen (baseSlice U) ∧ ∀ (r : ℝ) (hr : r ≠ 0), ptF r ∈ U → ptT r hr ∈ U

private instance instTopSpaceX : TopologicalSpace SpaceX where
  IsOpen := isOpenX
  isOpen_univ := ⟨isOpen_univ, fun _ _ _ => trivial⟩
  isOpen_inter U V hU hV :=
    ⟨hU.1.inter hV.1, fun r hr h => ⟨hU.2 r hr h.1, hV.2 r hr h.2⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, fun r hr h => ?_⟩
    · have heq : baseSlice (⋃₀ S) = ⋃ U ∈ S, baseSlice U := by
        ext r
        simp [baseSlice]
      rw [heq]
      exact isOpen_biUnion fun U hU => (hS U hU).1
    · rcases h with ⟨U, hU, hrU⟩
      exact ⟨U, hU, (hS U hU).2 r hr hrU⟩

private abbrev Ω := TopologicalSpace.Opens SpaceX

private theorem mem_top_Ω (p : SpaceX) : p ∈ (⊤ : Ω) := trivial

private theorem not_mem_bot_Ω (p : SpaceX) : ¬ (p ∈ (⊥ : Ω)) := id

private theorem hMP {u a b : Ω} (h1 : u ≤ a ⇨ b) (h2 : u ≤ a) : u ≤ b :=
  le_trans (le_inf le_rfl h2) (le_himp_iff.mp h1)

private theorem hAllElim {u : Ω} {ι : Sort*} {f : ι → Ω}
    (h : u ≤ ⨅ i, f i) (i : ι) : u ≤ f i :=
  le_trans h (iInf_le f i)

private theorem hExElim {u b : Ω} {ι : Sort*} {f : ι → Ω}
    (h1 : u ≤ ⨆ i, f i) (h2 : ∀ i, u ⊓ f i ≤ b) : u ≤ b := by
  have h : u ≤ u ⊓ ⨆ i, f i := le_inf le_rfl h1
  rw [inf_iSup_eq] at h
  exact le_trans h (iSup_le h2)

private theorem hOrElim {u a b c : Ω}
    (h1 : u ≤ a ⊔ b) (h2 : u ⊓ a ≤ c) (h3 : u ⊓ b ≤ c) : u ≤ c := by
  have h : u ≤ u ⊓ (a ⊔ b) := le_inf le_rfl h1
  rw [inf_sup_left] at h
  exact le_trans h (sup_le h2 h3)

private theorem hPoint {u v : Ω} (h : ∀ p ∈ u, ∃ w : Ω, p ∈ w ∧ w ⊓ u ≤ v) : u ≤ v := by
  intro p hp
  rcases h p hp with ⟨w, hpw, hw⟩
  exact hw ⟨hpw, hp⟩

private theorem himp_antitone_left {a a' b : Ω} (h : a' ≤ a) : a ⇨ b ≤ a' ⇨ b :=
  le_himp_iff.mpr (le_trans (inf_le_inf_left _ h) (le_himp_iff.mp le_rfl))

private theorem himp_monotone_right {a b b' : Ω} (h : b ≤ b') : a ⇨ b ≤ a ⇨ b' :=
  le_himp_iff.mpr (le_trans (le_himp_iff.mp le_rfl) h)

private theorem hIff_symm {a b : Ω} : (a ⇨ b) ⊓ (b ⇨ a) ≤ (b ⇨ a) ⊓ (a ⇨ b) :=
  inf_comm (a ⇨ b) (b ⇨ a) ▸ le_rfl

private theorem hBot_of_inf_le_bot {u a : Ω} (h1 : u ≤ a) (h2 : u ≤ a ⇨ ⊥) : u ≤ ⊥ :=
  hMP h2 h1

private def singletonT (r : ℝ) (hr : r ≠ 0) : Ω :=
  ⟨{ptT r hr}, by
    refine ⟨?_, fun s hs h => ?_⟩
    · have : baseSlice {ptT r hr} = ∅ := by
        ext s
        simp only [baseSlice, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        intro h
        exact Bool.false_ne_true (congrArg (fun x => x.val.2) h)
      rw [this]
      exact isOpen_empty
    · exact absurd (congrArg (fun x => x.val.2) h) Bool.false_ne_true⟩

private theorem mem_singletonT {r : ℝ} (hr : r ≠ 0) : ptT r hr ∈ singletonT r hr := rfl

private theorem eq_of_mem_singletonT {r : ℝ} {hr : r ≠ 0} {p : SpaceX}
    (hp : p ∈ singletonT r hr) : p = ptT r hr := hp

private def bandOpen (a b : ℝ) : Ω :=
  ⟨{p : SpaceX | p.val.1 ∈ Set.Ioo a b}, by
    refine ⟨?_, fun r hr h => h⟩
    have : baseSlice {p : SpaceX | p.val.1 ∈ Set.Ioo a b} = Set.Ioo a b := rfl
    rw [this]
    exact isOpen_Ioo⟩

private theorem ptF_mem_band {a b r : ℝ} (h : r ∈ Set.Ioo a b) : ptF r ∈ bandOpen a b := h

private theorem ptT_mem_band {a b r : ℝ} (hr : r ≠ 0) (h : r ∈ Set.Ioo a b) :
    ptT r hr ∈ bandOpen a b := h

private theorem ptT_mem_of_ptF {U : Ω} {r : ℝ} (hr : r ≠ 0) (h : ptF r ∈ U) : ptT r hr ∈ U :=
  U.isOpen.2 r hr h

private theorem open_mem_band {U : Ω} {r : ℝ} (h : ptF r ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ bandOpen (r - ε) (r + ε) ≤ U := by
  have ho : IsOpen (baseSlice (U : Set SpaceX)) := U.isOpen.1
  rcases Metric.isOpen_iff.mp ho r h with ⟨ε, hε, hball⟩
  refine ⟨ε, hε, fun p hp => ?_⟩
  rcases p with ⟨⟨s, b⟩, hne⟩
  have hdist : dist s r < ε := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hsf : ptF s ∈ U := hball hdist
  cases b with
  | false => exact hsf
  | true =>
    have hs0 : s ≠ 0 := fun h0 => hne (Prod.ext h0 rfl)
    exact U.isOpen.2 s hs0 hsf

private theorem bandOpen_clopen {a b : ℝ} {U V : Ω}
    (hcov : bandOpen a b ≤ U ⊔ V) (hdisj : bandOpen a b ⊓ U ⊓ V ≤ ⊥) :
    bandOpen a b ≤ U ∨ bandOpen a b ≤ V := by
  have hpre : IsPreconnected (Set.Ioo a b) := isPreconnected_Ioo
  have hsub : Set.Ioo a b ⊆ baseSlice U ∪ baseSlice V := fun r hr => hcov hr
  by_cases hU : (Set.Ioo a b ∩ baseSlice U).Nonempty
  · by_cases hV : (Set.Ioo a b ∩ baseSlice V).Nonempty
    · rcases hpre (baseSlice U) (baseSlice V) U.isOpen.1 V.isOpen.1 hsub hU hV with
        ⟨r, hr, hrU, hrV⟩
      exact absurd (hdisj ⟨⟨hr, hrU⟩, hrV⟩) (not_mem_bot_Ω _)
    · left
      intro p hp
      rcases p with ⟨⟨s, b⟩, hne⟩
      have hsf : s ∈ baseSlice U := by
        rcases hsub hp with hsU | hsV
        · exact hsU
        · exact absurd ⟨s, hp, hsV⟩ hV
      cases b with
      | false => exact hsf
      | true => exact U.isOpen.2 s (fun h0 => hne (Prod.ext h0 rfl)) hsf
  · right
    intro p hp
    rcases p with ⟨⟨s, b⟩, hne⟩
    have hsf : s ∈ baseSlice V := by
      rcases hsub hp with hsU | hsV
      · exact absurd ⟨s, hp, hsU⟩ hU
      · exact hsV
    cases b with
    | false => exact hsf
    | true => exact V.isOpen.2 s (fun h0 => hne (Prod.ext h0 rfl)) hsf

private theorem spaceX_cases (p : SpaceX) :
    (∃ r : ℝ, p = ptF r) ∨ (∃ (r : ℝ) (hr : r ≠ 0), p = ptT r hr) := by
  rcases p with ⟨⟨r, b⟩, hne⟩
  cases b with
  | false => exact Or.inl ⟨r, rfl⟩
  | true => exact Or.inr ⟨r, fun h0 => hne (Prod.ext h0 rfl), rfl⟩

private theorem local_connected_nhd {u : Ω} {p : SpaceX} (hp : p ∈ u) :
    ∃ w : Ω, p ∈ w ∧ w ≤ u ∧
      ∀ A B : Ω, w ≤ A ⊔ B → w ⊓ A ⊓ B ≤ ⊥ → w ≤ A ∨ w ≤ B := by
  rcases spaceX_cases p with ⟨r, rfl⟩ | ⟨r, hr, rfl⟩
  · rcases open_mem_band hp with ⟨ε, hε, hband⟩
    refine ⟨bandOpen (r - ε) (r + ε), ?_, hband, fun A B hc hd => bandOpen_clopen hc hd⟩
    exact ptF_mem_band ⟨by linarith, by linarith⟩
  · refine ⟨singletonT r hr, mem_singletonT hr, ?_, fun A B hc hd => ?_⟩
    · intro q hq
      rw [eq_of_mem_singletonT hq]
      exact hp
    · rcases hc (mem_singletonT hr) with hA | hB
      · left; intro q hq; rw [eq_of_mem_singletonT hq]; exact hA
      · right; intro q hq; rw [eq_of_mem_singletonT hq]; exact hB

/-! ### Section 2: The Heyting-valued universe `HSet` over `Ω` -/

private inductive HSet : Type 1
  | mk (dom : Type) (elem : dom → HSet) (val : dom → Ω)

private def hEq : HSet → HSet → Ω
  | .mk dx ex vx, .mk dy ey vy =>
    (⨅ i : dx, vx i ⇨ ⨆ j : dy, vy j ⊓ hEq (ex i) (ey j)) ⊓
    (⨅ j : dy, vy j ⇨ ⨆ i : dx, vx i ⊓ hEq (ex i) (ey j))

private def hMem (x : HSet) : HSet → Ω
  | .mk dy ey vy => ⨆ j : dy, vy j ⊓ hEq x (ey j)

private theorem hEq_refl (x : HSet) : hEq x x = ⊤ := by
  induction x with
  | mk dx ex vx ih =>
    apply top_unique
    refine le_inf ?_ ?_
    · refine le_iInf fun i => le_himp_iff.mpr ?_
      refine le_trans ?_ (le_iSup (fun j => vx j ⊓ hEq (ex i) (ex j)) i)
      simp [ih i]
    · refine le_iInf fun i => le_himp_iff.mpr ?_
      refine le_trans ?_ (le_iSup (fun j => vx j ⊓ hEq (ex j) (ex i)) i)
      simp [ih i]

private theorem hEq_symm (x y : HSet) : hEq x y = hEq y x := by
  induction x generalizing y with
  | mk dx ex vx ih =>
    cases y with
    | mk dy ey vy =>
      unfold hEq
      rw [inf_comm]
      congr 1
      · refine iInf_congr fun _ => congrArg _ (iSup_congr fun _ => congrArg _ (ih _ _))
      · refine iInf_congr fun _ => congrArg _ (iSup_congr fun _ => congrArg _ (ih _ _))

private theorem hEq_def (x y : HSet) :
    match x, y with
    | .mk dx ex vx, .mk dy ey vy =>
      hEq (.mk dx ex vx) (.mk dy ey vy) =
        (⨅ i : dx, vx i ⇨ hMem (ex i) (.mk dy ey vy)) ⊓
        (⨅ j : dy, vy j ⇨ hMem (ey j) (.mk dx ex vx)) := by
  cases x with
  | mk dx ex vx =>
    cases y with
    | mk dy ey vy =>
      unfold hEq hMem
      congr 1
      refine iInf_congr fun j => congrArg _ (iSup_congr fun i => ?_)
      rw [hEq_symm]

private theorem hEq_trans (x y z : HSet) : hEq x y ⊓ hEq y z ≤ hEq x z := by
  induction x generalizing y z with
  | mk dx ex vx ih =>
    cases y with
    | mk dy ey vy =>
      cases z with
      | mk dz ez vz =>
        unfold hEq
        refine le_inf ?_ ?_
        · refine le_iInf fun i => le_himp_iff.mpr ?_
          have h1 : hEq (.mk dx ex vx) (.mk dy ey vy) ⊓ hEq (.mk dy ey vy) (.mk dz ez vz) ⊓
              vx i ≤ ⨆ j : dy, vy j ⊓ hEq (ex i) (ey j) := by
            have := iInf_le (fun i => vx i ⇨ ⨆ j, vy j ⊓ hEq (ex i) (ey j)) i
            exact le_trans (inf_le_inf_right _ (le_trans inf_le_left inf_le_left))
              (le_himp_iff.mp this)
          refine hExElim h1 fun j => ?_
          have h2 : (hEq (.mk dx ex vx) (.mk dy ey vy) ⊓ hEq (.mk dy ey vy) (.mk dz ez vz) ⊓
              vx i) ⊓ (vy j ⊓ hEq (ex i) (ey j)) ≤
              ⨆ k : dz, vz k ⊓ hEq (ey j) (ez k) := by
            have := iInf_le (fun j => vy j ⇨ ⨆ k, vz k ⊓ hEq (ey j) (ez k)) j
            exact le_trans
              (le_inf (le_trans inf_le_left (le_trans inf_le_left (le_trans inf_le_right
                inf_le_left))) (le_trans inf_le_right inf_le_left))
              (le_himp_iff.mp this)
          refine hExElim h2 fun k => ?_
          refine le_trans ?_ (le_iSup (fun k => vz k ⊓ hEq (ex i) (ez k)) k)
          refine le_inf (le_trans inf_le_right inf_le_left) ?_
          exact le_trans
            (le_inf (le_trans inf_le_left (le_trans inf_le_right inf_le_right))
              (le_trans inf_le_right inf_le_right))
            (ih i (ey j) (ez k))
        · refine le_iInf fun k => le_himp_iff.mpr ?_
          have h1 : hEq (.mk dx ex vx) (.mk dy ey vy) ⊓ hEq (.mk dy ey vy) (.mk dz ez vz) ⊓
              vz k ≤ ⨆ j : dy, vy j ⊓ hEq (ey j) (ez k) := by
            have := iInf_le (fun k => vz k ⇨ ⨆ j, vy j ⊓ hEq (ey j) (ez k)) k
            exact le_trans (inf_le_inf_right _ (le_trans inf_le_right inf_le_right))
              (le_himp_iff.mp this)
          refine hExElim h1 fun j => ?_
          have h2 : (hEq (.mk dx ex vx) (.mk dy ey vy) ⊓ hEq (.mk dy ey vy) (.mk dz ez vz) ⊓
              vz k) ⊓ (vy j ⊓ hEq (ey j) (ez k)) ≤
              ⨆ i : dx, vx i ⊓ hEq (ex i) (ey j) := by
            have := iInf_le (fun j => vy j ⇨ ⨆ i, vx i ⊓ hEq (ex i) (ey j)) j
            exact le_trans
              (le_inf (le_trans inf_le_left (le_trans inf_le_left (le_trans inf_le_left
                inf_le_right))) (le_trans inf_le_right inf_le_left))
              (le_himp_iff.mp this)
          refine hExElim h2 fun i => ?_
          refine le_trans ?_ (le_iSup (fun i => vx i ⊓ hEq (ex i) (ez k)) i)
          refine le_inf (le_trans inf_le_right inf_le_left) ?_
          exact le_trans
            (le_inf (le_trans inf_le_right inf_le_right)
              (le_trans inf_le_left (le_trans inf_le_right inf_le_right)))
            (ih i (ey j) (ez k))

private theorem hMem_congr_left {x x' y : HSet} : hEq x x' ⊓ hMem x y ≤ hMem x' y := by
  cases y with
  | mk dy ey vy =>
    unfold hMem
    rw [inf_iSup_eq]
    refine iSup_le fun j => le_trans ?_ (le_iSup (fun j => vy j ⊓ hEq x' (ey j)) j)
    refine le_inf (le_trans inf_le_right inf_le_left) ?_
    rw [hEq_symm x x']
    exact le_trans (le_inf inf_le_left (le_trans inf_le_right inf_le_right)) (hEq_trans x' x (ey j))

private theorem hMem_congr_right {x y y' : HSet} : hEq y y' ⊓ hMem x y ≤ hMem x y' := by
  cases y with
  | mk dy ey vy =>
    unfold hMem
    rw [inf_iSup_eq]
    refine iSup_le fun j => ?_
    have h1 : hEq (.mk dy ey vy) y' ⊓ (vy j ⊓ hEq x (ey j)) ≤ hMem (ey j) y' := by
      cases y' with
      | mk dz ez vz =>
        have hstep : hEq (.mk dy ey vy) (.mk dz ez vz) ≤ vy j ⇨ hMem (ey j) (.mk dz ez vz) := by
          have hd := hEq_def (.mk dy ey vy) (.mk dz ez vz)
          simp only at hd
          rw [hd]
          exact hAllElim inf_le_left j
        exact hMP (le_trans inf_le_left hstep) (le_trans inf_le_right inf_le_left)
    exact le_trans (le_inf (hEq_symm (ey j) x ▸ le_trans inf_le_right inf_le_right) h1)
      hMem_congr_left

private theorem hMem_dom {dx : Type} {ex : dx → HSet} {vx : dx → Ω} (i : dx) :
    vx i ≤ hMem (ex i) (.mk dx ex vx) := by
  unfold hMem
  refine le_trans ?_ (le_iSup (fun j => vx j ⊓ hEq (ex i) (ex j)) i)
  simp [hEq_refl]

private theorem hExt {x y : HSet} :
    (⨅ z : HSet, (hMem z x ⇨ hMem z y) ⊓ (hMem z y ⇨ hMem z x)) ≤ hEq x y := by
  cases x with
  | mk dx ex vx =>
    cases y with
    | mk dy ey vy =>
      have hd := hEq_def (.mk dx ex vx) (.mk dy ey vy)
      simp only at hd
      rw [hd]
      refine le_inf ?_ ?_
      · refine le_iInf fun i => le_himp_iff.mpr ?_
        exact hMP (le_trans (le_trans inf_le_left (iInf_le
          (fun z => (hMem z (.mk dx ex vx) ⇨ hMem z (.mk dy ey vy)) ⊓
            (hMem z (.mk dy ey vy) ⇨ hMem z (.mk dx ex vx))) (ex i))) inf_le_left)
          (le_trans inf_le_right (hMem_dom i))
      · refine le_iInf fun j => le_himp_iff.mpr ?_
        exact hMP (le_trans (le_trans inf_le_left (iInf_le
          (fun z => (hMem z (.mk dx ex vx) ⇨ hMem z (.mk dy ey vy)) ⊓
            (hMem z (.mk dy ey vy) ⇨ hMem z (.mk dx ex vx))) (ey j))) inf_le_right)
          (le_trans inf_le_right (hMem_dom j))

private theorem hMem_le_left {u : Ω} {x x' y : HSet}
    (he : u ≤ hEq x x') (hm : u ≤ hMem x y) : u ≤ hMem x' y :=
  le_trans (le_inf he hm) hMem_congr_left

private theorem hMem_le_right {u : Ω} {x y y' : HSet}
    (he : u ≤ hEq y y') (hm : u ≤ hMem x y) : u ≤ hMem x y' :=
  le_trans (le_inf he hm) hMem_congr_right

private theorem hEq_trans' {u : Ω} {x y z : HSet}
    (h1 : u ≤ hEq x y) (h2 : u ≤ hEq y z) : u ≤ hEq x z :=
  le_trans (le_inf h1 h2) (hEq_trans x y z)

private theorem hEq_symm' {u : Ω} {x y : HSet} (h : u ≤ hEq x y) : u ≤ hEq y x :=
  hEq_symm x y ▸ h

private theorem hBAll_dom {dx : Type} {ex : dx → HSet} {vx : dx → Ω} {f : HSet → Ω}
    (hcongr : ∀ a b, hEq a b ⊓ f a ≤ f b) :
    (⨅ x : HSet, hMem x (.mk dx ex vx) ⇨ f x) = ⨅ i : dx, vx i ⇨ f (ex i) := by
  apply le_antisymm
  · refine le_iInf fun i => le_himp_iff.mpr ?_
    exact hMP (le_trans inf_le_left (iInf_le _ (ex i))) (le_trans inf_le_right (hMem_dom i))
  · refine le_iInf fun x => le_himp_iff.mpr ?_
    unfold hMem
    rw [inf_iSup_eq]
    refine iSup_le fun i => ?_
    have hfi : (⨅ j, vx j ⇨ f (ex j)) ⊓ (vx i ⊓ hEq x (ex i)) ≤ f (ex i) :=
      hMP (le_trans inf_le_left (iInf_le _ i)) (le_trans inf_le_right inf_le_left)
    have heq : (⨅ j, vx j ⇨ f (ex j)) ⊓ (vx i ⊓ hEq x (ex i)) ≤ hEq (ex i) x :=
      hEq_symm' (le_trans inf_le_right inf_le_right)
    exact le_trans (le_inf heq hfi) (hcongr (ex i) x)

private theorem hBEx_dom {dx : Type} {ex : dx → HSet} {vx : dx → Ω} {f : HSet → Ω}
    (hcongr : ∀ a b, hEq a b ⊓ f a ≤ f b) :
    (⨆ x : HSet, hMem x (.mk dx ex vx) ⊓ f x) = ⨆ i : dx, vx i ⊓ f (ex i) := by
  apply le_antisymm
  · refine iSup_le fun x => ?_
    unfold hMem
    rw [iSup_inf_eq]
    refine iSup_le fun i => le_trans ?_ (le_iSup (fun j => vx j ⊓ f (ex j)) i)
    refine le_inf (le_trans inf_le_left inf_le_left) ?_
    exact le_trans (le_inf (le_trans inf_le_left inf_le_right) inf_le_right) (hcongr x (ex i))
  · refine iSup_le fun i => le_trans ?_ (le_iSup (fun x => hMem x (.mk dx ex vx) ⊓ f x) (ex i))
    exact le_inf (le_trans inf_le_left (hMem_dom i)) inf_le_right

/-! ### Section 3: Formula semantics and soundness of `IZF` -/

private def consEnv {n : ℕ} (a : HSet) (env : Fin n → HSet) : Fin (n + 1) → HSet
  | ⟨0, _⟩ => a
  | ⟨k + 1, hk⟩ => env ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private def eval : {n : ℕ} → (Fin n → HSet) → Formula n → Ω
  | _, env, .eq x y => hEq (env x) (env y)
  | _, env, .mem x y => hMem (env x) (env y)
  | _, _, .bot => ⊥
  | _, env, .and φ ψ => eval env φ ⊓ eval env ψ
  | _, env, .or φ ψ => eval env φ ⊔ eval env ψ
  | _, env, .imp φ ψ => eval env φ ⇨ eval env ψ
  | _, env, .all φ => ⨅ a : HSet, eval (consEnv a env) φ
  | _, env, .ex φ => ⨆ a : HSet, eval (consEnv a env) φ

private theorem consEnv_liftRen {n m : ℕ} (a : HSet) (ρ : Fin n → Fin m) (env : Fin m → HSet) :
    consEnv a env ∘ liftRen ρ = consEnv a (env ∘ ρ) := by
  funext i
  cases i with
  | mk k hk =>
    cases k with
    | zero => rfl
    | succ k' => rfl

private theorem eval_rename {n m : ℕ} (ρ : Fin n → Fin m) (env : Fin m → HSet) (φ : Formula n) :
    eval env (φ.rename ρ) = eval (env ∘ ρ) φ := by
  induction φ generalizing m with
  | eq x y => rfl
  | mem x y => rfl
  | bot => rfl
  | and φ ψ ih1 ih2 => simp only [Formula.rename, eval, ih1, ih2]
  | or φ ψ ih1 ih2 => simp only [Formula.rename, eval, ih1, ih2]
  | imp φ ψ ih1 ih2 => simp only [Formula.rename, eval, ih1, ih2]
  | all φ ih =>
    simp only [Formula.rename, eval]
    exact iInf_congr fun a => by rw [ih, consEnv_liftRen]
  | ex φ ih =>
    simp only [Formula.rename, eval]
    exact iSup_congr fun a => by rw [ih, consEnv_liftRen]

private theorem env_comp_inst0 {n : ℕ} (y : Fin n) (env : Fin n → HSet) :
    env ∘ inst0 y = consEnv (env y) env := by
  funext i
  cases i with
  | mk k hk =>
    cases k with
    | zero => rfl
    | succ k' => rfl

private theorem env_eq_symm {n : ℕ} (e1 e2 : Fin n → HSet) :
    (⨅ i : Fin n, hEq (e1 i) (e2 i)) = ⨅ i : Fin n, hEq (e2 i) (e1 i) :=
  iInf_congr fun i => hEq_symm (e1 i) (e2 i)

private theorem eval_congr {n : ℕ} (e1 e2 : Fin n → HSet) (φ : Formula n) :
    (⨅ i : Fin n, hEq (e1 i) (e2 i)) ⊓ eval e1 φ ≤ eval e2 φ := by
  induction φ with
  | eq x y =>
    simp only [eval]
    have hx : (⨅ i, hEq (e1 i) (e2 i)) ⊓ hEq (e1 x) (e1 y) ≤ hEq (e2 x) (e1 x) :=
      hEq_symm' (hAllElim inf_le_left x)
    have hy : (⨅ i, hEq (e1 i) (e2 i)) ⊓ hEq (e1 x) (e1 y) ≤ hEq (e1 y) (e2 y) :=
      hAllElim inf_le_left y
    exact hEq_trans' (hEq_trans' hx inf_le_right) hy
  | mem x y =>
    simp only [eval]
    have hx : (⨅ i, hEq (e1 i) (e2 i)) ⊓ hMem (e1 x) (e1 y) ≤ hEq (e1 x) (e2 x) :=
      hAllElim inf_le_left x
    have hy : (⨅ i, hEq (e1 i) (e2 i)) ⊓ hMem (e1 x) (e1 y) ≤ hEq (e1 y) (e2 y) :=
      hAllElim inf_le_left y
    exact hMem_le_right hy (hMem_le_left hx inf_le_right)
  | bot => exact inf_le_right
  | and φ ψ ih1 ih2 =>
    exact le_inf
      (le_trans (inf_le_inf_left _ inf_le_left) (ih1 e1 e2))
      (le_trans (inf_le_inf_left _ inf_le_right) (ih2 e1 e2))
  | or φ ψ ih1 ih2 =>
    simp only [eval]
    rw [inf_sup_left]
    exact sup_le
      (le_trans (ih1 e1 e2) le_sup_left)
      (le_trans (ih2 e1 e2) le_sup_right)
  | imp φ ψ ih1 ih2 =>
    simp only [eval]
    refine le_himp_iff.mpr ?_
    have hφ : ((⨅ i, hEq (e1 i) (e2 i)) ⊓ (eval e1 φ ⇨ eval e1 ψ)) ⊓ eval e2 φ ≤ eval e1 φ := by
      have hs : (⨅ i, hEq (e1 i) (e2 i)) ≤ ⨅ i, hEq (e2 i) (e1 i) :=
        (env_eq_symm e1 e2).le
      exact le_trans (le_inf (le_trans (le_trans inf_le_left inf_le_left) hs) inf_le_right)
        (ih1 e2 e1)
    have hψ : ((⨅ i, hEq (e1 i) (e2 i)) ⊓ (eval e1 φ ⇨ eval e1 ψ)) ⊓ eval e2 φ ≤ eval e1 ψ :=
      hMP (le_trans inf_le_left inf_le_right) hφ
    exact le_trans (le_inf (le_trans inf_le_left inf_le_left) hψ) (ih2 e1 e2)
  | all φ ih =>
    simp only [eval]
    refine le_iInf fun a => ?_
    have hc : (⨅ i, hEq (e1 i) (e2 i)) ≤ ⨅ i, hEq (consEnv a e1 i) (consEnv a e2 i) := by
      refine le_iInf fun i => ?_
      cases i with
      | mk k hk =>
        cases k with
        | zero => simp [consEnv, hEq_refl]
        | succ k' => exact hAllElim le_rfl (⟨k', Nat.lt_of_succ_lt_succ hk⟩ : Fin _)
    exact le_trans (le_inf (le_trans inf_le_left hc) (hAllElim inf_le_right a))
      (ih (consEnv a e1) (consEnv a e2))
  | ex φ ih =>
    simp only [eval]
    rw [inf_iSup_eq]
    refine iSup_le fun a => le_trans ?_ (le_iSup (fun a => eval (consEnv a e2) φ) a)
    have hc : (⨅ i, hEq (e1 i) (e2 i)) ≤ ⨅ i, hEq (consEnv a e1 i) (consEnv a e2 i) := by
      refine le_iInf fun i => ?_
      cases i with
      | mk k hk =>
        cases k with
        | zero => simp [consEnv, hEq_refl]
        | succ k' => exact hAllElim le_rfl (⟨k', Nat.lt_of_succ_lt_succ hk⟩ : Fin _)
    exact le_trans (le_inf (le_trans inf_le_left hc) inf_le_right)
      (ih (consEnv a e1) (consEnv a e2))

private theorem eval_congr0 {n : ℕ} (env : Fin n → HSet) (φ : Formula (n + 1)) (a b : HSet) :
    hEq a b ⊓ eval (consEnv a env) φ ≤ eval (consEnv b env) φ := by
  have hc : hEq a b ≤ ⨅ i : Fin (n + 1), hEq (consEnv a env i) (consEnv b env i) := by
    refine le_iInf fun i => ?_
    cases i with
    | mk k hk =>
      cases k with
      | zero => exact le_rfl
      | succ k' => simp [consEnv, hEq_refl]
  exact le_trans (inf_le_inf_right _ hc) (eval_congr _ _ φ)

private theorem eval_closeAll {n : ℕ} (φ : Formula n) (h : ∀ env : Fin n → HSet, eval env φ = ⊤) :
    eval Fin.elim0 (closeAll φ) = ⊤ := by
  induction n with
  | zero => exact h Fin.elim0
  | succ k ih =>
    exact ih (.all φ) fun env => top_unique (le_iInf fun a => (h (consEnv a env)).symm.le)

private def ctxVal {n : ℕ} (env : Fin n → HSet) : List (Formula n) → Ω
  | [] => ⊤
  | φ :: Γ => eval env φ ⊓ ctxVal env Γ

private theorem ctxVal_mem {n : ℕ} {env : Fin n → HSet} {Γ : List (Formula n)} {φ : Formula n}
    (h : φ ∈ Γ) : ctxVal env Γ ≤ eval env φ := by
  induction Γ with
  | nil => cases h
  | cons ψ rest ih =>
    cases h with
    | head => exact inf_le_left
    | tail _ hm => exact le_trans inf_le_right (ih hm)

private theorem ctxVal_map_succ {n : ℕ} (a : HSet) (env : Fin n → HSet) (Γ : List (Formula n)) :
    ctxVal (consEnv a env) (Γ.map (Formula.rename Fin.succ)) = ctxVal env Γ := by
  induction Γ with
  | nil => rfl
  | cons ψ rest ih =>
    simp only [List.map_cons, ctxVal, eval_rename, ih]
    rfl

private theorem eval_bAll {n : ℕ} (env : Fin n → HSet) (s : Fin n) (φ : Formula (n + 1)) :
    eval env (.bAll s φ) = ⨅ a : HSet, hMem a (env s) ⇨ eval (consEnv a env) φ := rfl

private theorem eval_bEx {n : ℕ} (env : Fin n → HSet) (s : Fin n) (φ : Formula (n + 1)) :
    eval env (.bEx s φ) = ⨆ a : HSet, hMem a (env s) ⊓ eval (consEnv a env) φ := rfl

private theorem eval_not {n : ℕ} (env : Fin n → HSet) (φ : Formula n) :
    eval env (.not φ) = eval env φ ⇨ ⊥ := rfl

private theorem eval_iff {n : ℕ} (env : Fin n → HSet) (φ ψ : Formula n) :
    eval env (.iff φ ψ) = (eval env φ ⇨ eval env ψ) ⊓ (eval env ψ ⇨ eval env φ) := rfl

/-! #### Constructors in `HSet` -/

private def hEmpty : HSet :=
  .mk PEmpty PEmpty.elim PEmpty.elim

private theorem hMem_hEmpty (x : HSet) : hMem x hEmpty = ⊥ := by
  unfold hMem hEmpty
  exact iSup_eq_bot.mpr fun i => i.elim

private def hPair (a b : HSet) : HSet :=
  .mk Bool (fun | false => a | true => b) (fun _ => ⊤)

private theorem hMem_hPair (z a b : HSet) : hMem z (hPair a b) = hEq z a ⊔ hEq z b := by
  unfold hMem hPair
  apply le_antisymm
  · refine iSup_le fun c => ?_
    cases c <;> simp
  · refine sup_le ?_ ?_
    · refine le_trans ?_ (le_iSup _ false); simp
    · refine le_trans ?_ (le_iSup _ true); simp

private def hSucc (x : HSet) : HSet :=
  match x with
  | .mk dx ex vx =>
    .mk (Option dx) (fun | none => .mk dx ex vx | some i => ex i) (fun | none => ⊤ | some i => vx i)

private theorem hMem_hSucc (z x : HSet) : hMem z (hSucc x) = hMem z x ⊔ hEq z x := by
  cases x with
  | mk dx ex vx =>
    change (⨆ o : Option dx, (match o with | none => ⊤ | some i => vx i) ⊓
      hEq z (match o with | none => .mk dx ex vx | some i => ex i)) =
      (⨆ i : dx, vx i ⊓ hEq z (ex i)) ⊔ hEq z (.mk dx ex vx)
    apply le_antisymm
    · refine iSup_le fun o => ?_
      cases o with
      | none => exact le_trans inf_le_right le_sup_right
      | some i => exact le_trans (le_iSup (fun j => vx j ⊓ hEq z (ex j)) i) le_sup_left
    · refine sup_le ?_ ?_
      · exact iSup_le fun i => le_iSup (fun o : Option dx =>
          (match o with | none => ⊤ | some i => vx i) ⊓
          hEq z (match o with | none => .mk dx ex vx | some i => ex i)) (some i)
      · refine le_trans ?_ (le_iSup (fun o : Option dx =>
          (match o with | none => ⊤ | some i => vx i) ⊓
          hEq z (match o with | none => .mk dx ex vx | some i => ex i)) none)
        simp

private def hOrdPair (a b : HSet) : HSet :=
  hPair (hPair a a) (hPair a b)

private def hNat : ℕ → HSet
  | 0 => hEmpty
  | n + 1 => hSucc (hNat n)

private def hOmega : HSet :=
  .mk ℕ hNat (fun _ => ⊤)

/-! #### Verification of all 10 `IZF` axiom schemas -/

private theorem eval_axExt : eval Fin.elim0 axExt = ⊤ := by
  apply top_unique
  refine le_iInf fun x => le_iInf fun y => le_himp_iff.mpr ?_
  exact le_trans inf_le_right hExt

private theorem eval_axEmpty : eval Fin.elim0 axEmpty = ⊤ := by
  apply top_unique
  refine le_trans ?_ (le_iSup _ hEmpty)
  refine le_iInf fun z => le_himp_iff.mpr ?_
  change (⊤ : Ω) ⊓ hMem z hEmpty ≤ ⊥
  rw [hMem_hEmpty, inf_bot_eq]

private theorem eval_axPair : eval Fin.elim0 axPair = ⊤ := by
  apply top_unique
  refine le_iInf fun a => le_iInf fun b => ?_
  refine le_trans ?_ (le_iSup _ (hPair a b))
  refine le_iInf fun z => ?_
  simp [eval, Formula.iff, consEnv, hMem_hPair]

private theorem mem_hMP {p : SpaceX} {a b : Ω} (h1 : p ∈ a ⇨ b) (h2 : p ∈ a) : p ∈ b :=
  let ⟨_, hW, hpW⟩ := TopologicalSpace.Opens.mem_himp.mp h1
  hW ⟨hpW, h2⟩

private theorem mem_hAll {p : SpaceX} {ι : Sort*} {f : ι → Ω}
    (h : p ∈ ⨅ i, f i) (i : ι) : p ∈ f i :=
  iInf_le f i h

private theorem mem_hEx {p : SpaceX} {ι : Sort*} {f : ι → Ω}
    (i : ι) (h : p ∈ f i) : p ∈ ⨆ i, f i :=
  TopologicalSpace.Opens.mem_iSup.mpr ⟨i, h⟩

private theorem mem_hEx_e {p : SpaceX} {ι : Sort*} {f : ι → Ω}
    (h : p ∈ ⨆ i, f i) : ∃ i, p ∈ f i :=
  TopologicalSpace.Opens.mem_iSup.mp h

private theorem mem_hEq_r (p : SpaceX) (x : HSet) : p ∈ hEq x x := by
  rw [hEq_refl]; trivial

private theorem mem_hEq_s {p : SpaceX} {x y : HSet} (h : p ∈ hEq x y) : p ∈ hEq y x := by
  rwa [hEq_symm]

private theorem mem_hEq_t {p : SpaceX} {x y z : HSet}
    (h1 : p ∈ hEq x y) (h2 : p ∈ hEq y z) : p ∈ hEq x z :=
  hEq_trans x y z ⟨h1, h2⟩

private theorem mem_hMem_l {p : SpaceX} {x x' y : HSet}
    (he : p ∈ hEq x x') (hm : p ∈ hMem x y) : p ∈ hMem x' y :=
  hMem_congr_left ⟨he, hm⟩

private theorem mem_hMem_r {p : SpaceX} {x y y' : HSet}
    (he : p ∈ hEq y y') (hm : p ∈ hMem x y) : p ∈ hMem x y' :=
  hMem_congr_right ⟨he, hm⟩

private theorem mem_eval_congr0 {p : SpaceX} {n : ℕ} {env : Fin n → HSet}
    {φ : Formula (n + 1)} {a b : HSet}
    (he : p ∈ hEq a b) (hφ : p ∈ eval (consEnv a env) φ) : p ∈ eval (consEnv b env) φ :=
  eval_congr0 env φ a b ⟨he, hφ⟩

private theorem cons0 {n : ℕ} (a : HSet) (e : Fin n → HSet) : consEnv a e 0 = a := rfl

private theorem consS {n : ℕ} (a : HSet) (e : Fin n → HSet) (i : Fin n) :
    consEnv a e i.succ = e i := rfl

private theorem hMem_mk_iff {p : SpaceX} {x : HSet} {d : Type} {e : d → HSet} {v : d → Ω} :
    p ∈ hMem x (.mk d e v) ↔ ∃ i : d, p ∈ v i ∧ p ∈ hEq x (e i) :=
  TopologicalSpace.Opens.mem_iSup

private theorem hExt_pt {u : Ω} {x y : HSet}
    (h1 : ∀ z, ∀ p ∈ u, p ∈ hMem z x → p ∈ hMem z y)
    (h2 : ∀ z, ∀ p ∈ u, p ∈ hMem z y → p ∈ hMem z x) : u ≤ hEq x y :=
  le_trans (le_iInf fun z => le_inf (le_himp_iff.mpr fun p ⟨hp, hx⟩ => h1 z p hp hx)
    (le_himp_iff.mpr fun p ⟨hp, hy⟩ => h2 z p hp hy)) hExt

private theorem hIff_pt {u a b : Ω}
    (h1 : ∀ p ∈ u, p ∈ a → p ∈ b) (h2 : ∀ p ∈ u, p ∈ b → p ∈ a) :
    u ≤ (a ⇨ b) ⊓ (b ⇨ a) :=
  le_inf (le_himp_iff.mpr fun p ⟨hp, ha⟩ => h1 p hp ha)
    (le_himp_iff.mpr fun p ⟨hp, hb⟩ => h2 p hp hb)

private def hDom : HSet → Type
  | .mk d _ _ => d

private def hElem : (x : HSet) → hDom x → HSet
  | .mk _ e _ => e

private def hVal : (x : HSet) → hDom x → Ω
  | .mk _ _ v => v

private theorem hMem_elem_iff {p : SpaceX} {x y : HSet} :
    p ∈ hMem x y ↔ ∃ j : hDom y, p ∈ hVal y j ∧ p ∈ hEq x (hElem y j) := by
  cases y with
  | mk d e v => exact hMem_mk_iff

private theorem hMem_hDom {p : SpaceX} {y : HSet} (j : hDom y) (hv : p ∈ hVal y j) :
    p ∈ hMem (hElem y j) y :=
  hMem_elem_iff.mpr ⟨j, hv, mem_hEq_r p _⟩

private theorem eval_axUnion : eval Fin.elim0 axUnion = ⊤ := by
  apply top_unique
  refine le_iInf fun a => ?_
  let u : HSet := .mk (Σ i : hDom a, hDom (hElem a i))
    (fun k => hElem (hElem a k.1) k.2)
    (fun k => hVal a k.1 ⊓ hVal (hElem a k.1) k.2)
  refine le_trans ?_ (le_iSup (fun b => eval (consEnv b (consEnv a Fin.elim0)) _) u)
  refine le_iInf fun z => hIff_pt (fun p _ hz => ?_) (fun p _ hz => ?_)
  · rcases hMem_mk_iff.mp hz with ⟨⟨i, j⟩, ⟨hvi, hvj⟩, hze⟩
    exact mem_hEx (hElem a i) ⟨hMem_hDom i hvi, hMem_elem_iff.mpr ⟨j, hvj, hze⟩⟩
  · rcases mem_hEx_e hz with ⟨y, hya, hzy⟩
    rcases hMem_elem_iff.mp hya with ⟨i, hvi, hye⟩
    rcases hMem_elem_iff.mp (mem_hMem_r hye hzy) with ⟨j, hvj, hze⟩
    exact hMem_mk_iff.mpr ⟨⟨i, j⟩, ⟨hvi, hvj⟩, hze⟩

private theorem hMem_hOmega_pt {p : SpaceX} {x : HSet} :
    p ∈ hMem x hOmega ↔ ∃ n : ℕ, p ∈ hEq x (hNat n) := by
  unfold hOmega
  rw [hMem_mk_iff]
  exact ⟨fun ⟨n, _, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨n, trivial, h⟩⟩

private theorem hMem_hOmega_nat (p : SpaceX) (n : ℕ) : p ∈ hMem (hNat n) hOmega :=
  hMem_hOmega_pt.mpr ⟨n, mem_hEq_r p _⟩

private theorem eval_isInductive_hOmega {n : ℕ} (env : Fin n → HSet) (w : Fin n)
    (hw : env w = hOmega) : eval env (isInductive w) = ⊤ := by
  apply top_unique
  refine le_inf ?_ ?_
  · intro p _
    refine mem_hEx hEmpty ⟨?_, ?_⟩
    · change p ∈ hMem hEmpty (env w); rw [hw]; exact hMem_hOmega_nat p 0
    · refine (show (⊤ : Ω) ≤ _ from le_iInf fun z => le_himp_iff.mpr fun q ⟨_, hq⟩ => ?_) trivial
      change q ∈ hMem z hEmpty at hq; rwa [hMem_hEmpty] at hq
  · refine le_iInf fun x => le_himp_iff.mpr fun p ⟨_, hx⟩ => ?_
    change p ∈ hMem x (env w) at hx
    rw [hw, hMem_hOmega_pt] at hx
    rcases hx with ⟨k, hxk⟩
    refine mem_hEx (hNat (k + 1)) ⟨?_, ?_⟩
    · change p ∈ hMem (hNat (k + 1)) (env w); rw [hw]; exact hMem_hOmega_nat p (k + 1)
    · have hsub : hEq x (hNat k) ≤ eval (consEnv (hNat (k + 1)) (consEnv x env)) (isSucc 0 1) := by
        refine le_iInf fun z => hIff_pt (fun q hq hz => ?_) (fun q hq hz => ?_)
        · change q ∈ hMem z (hSucc (hNat k)) at hz
          rw [hMem_hSucc] at hz
          rcases hz with h1 | h2
          · exact Or.inl (mem_hMem_r (mem_hEq_s hq) h1)
          · exact Or.inr (mem_hEq_t h2 (mem_hEq_s hq))
        · change q ∈ hMem z (hSucc (hNat k))
          rw [hMem_hSucc]
          rcases hz with h1 | h2
          · exact Or.inl (mem_hMem_r hq h1)
          · exact Or.inr (mem_hEq_t h2 hq)
      exact hsub hxk

private theorem eval_axInf : eval Fin.elim0 axInf = ⊤ := by
  apply top_unique
  refine le_trans ?_ (le_iSup (fun w => eval (consEnv w Fin.elim0) (isInductive 0)) hOmega)
  exact (eval_isInductive_hOmega (consEnv hOmega Fin.elim0) 0 rfl).symm.le

private theorem eval_axPow : eval Fin.elim0 axPow = ⊤ := by
  apply top_unique
  refine le_iInf fun a => ?_
  cases a with
  | mk da ea va =>
    let pset : HSet := .mk (da → Ω) (fun f => .mk da ea (fun i => va i ⊓ f i)) (fun _ => ⊤)
    refine le_trans ?_
      (le_iSup (fun b => eval (consEnv b (consEnv (.mk da ea va) Fin.elim0)) _) pset)
    refine le_iInf fun z => hIff_pt (fun p _ hz => ?_) (fun p _ hz => ?_)
    · rcases hMem_mk_iff.mp hz with ⟨f, _, hzf⟩
      have hsub : hEq z (.mk da ea fun i => va i ⊓ f i) ≤
          eval (consEnv z (consEnv pset (consEnv (.mk da ea va) Fin.elim0))) (isSub 0 2) := by
        refine le_iInf fun w => le_himp_iff.mpr fun q ⟨hq, hwm⟩ => ?_
        rcases hMem_mk_iff.mp (mem_hMem_r hq hwm) with ⟨i, ⟨hvi, _⟩, hwe⟩
        exact hMem_mk_iff.mpr ⟨i, hvi, hwe⟩
      exact hsub hzf
    · let f : da → Ω := fun i => hMem (ea i) z
      let w : HSet := .mk da ea (fun i => va i ⊓ f i)
      have heq : eval (consEnv z (consEnv pset (consEnv (.mk da ea va) Fin.elim0))) (isSub 0 2) ≤
          hEq z w := by
        refine hExt_pt (fun y q hq hyz => ?_) (fun y q _ hyw => ?_)
        · have hya : q ∈ hMem y (.mk da ea va) := mem_hMP (mem_hAll hq y) hyz
          rcases hMem_mk_iff.mp hya with ⟨i, hvi, hye⟩
          exact hMem_mk_iff.mpr ⟨i, ⟨hvi, mem_hMem_l hye hyz⟩, hye⟩
        · rcases hMem_mk_iff.mp hyw with ⟨i, ⟨_, hiz⟩, hye⟩
          exact mem_hMem_l (mem_hEq_s hye) hiz
      exact hMem_mk_iff.mpr ⟨f, trivial, heq hz⟩

private theorem eval_axSep {n : ℕ} (φ : Formula (n + 1)) : eval Fin.elim0 (axSep φ) = ⊤ := by
  refine eval_closeAll _ fun env => top_unique (le_iInf fun a => ?_)
  cases a with
  | mk da ea va =>
    let b : HSet := .mk da ea (fun i => va i ⊓ eval (consEnv (ea i) env) φ)
    have hren : ∀ z : HSet,
        eval (consEnv z (consEnv b (consEnv (.mk da ea va) env))) (φ.rename skip2After0) =
          eval (consEnv z env) φ := by
      intro z; rw [eval_rename]; congr 1; funext i
      rcases i with ⟨k, hk⟩; cases k <;> rfl
    refine le_trans ?_ (le_iSup (fun c => eval (consEnv c (consEnv (.mk da ea va) env)) _) b)
    refine le_iInf fun z => hIff_pt (fun p _ hz => ?_) (fun p _ hz => ?_)
    · change p ∈ hMem z b at hz
      rcases hMem_mk_iff.mp hz with ⟨i, ⟨hvi, hphi⟩, hze⟩
      refine ⟨hMem_mk_iff.mpr ⟨i, hvi, hze⟩, ?_⟩
      rw [hren z]
      exact mem_eval_congr0 (mem_hEq_s hze) hphi
    · rcases hz with ⟨hza, hphi⟩
      rw [hren z] at hphi
      rcases hMem_mk_iff.mp hza with ⟨i, hvi, hze⟩
      exact hMem_mk_iff.mpr ⟨i, ⟨hvi, mem_eval_congr0 hze hphi⟩, hze⟩

private theorem eval_congr1 {n : ℕ} (env : Fin n → HSet) (φ : Formula (n + 2))
    {y x x' : HSet} {p : SpaceX}
    (he : p ∈ hEq x x') (hφ : p ∈ eval (consEnv y (consEnv x env)) φ) :
    p ∈ eval (consEnv y (consEnv x' env)) φ := by
  have hc : p ∈ ⨅ i : Fin (n + 2),
      hEq (consEnv y (consEnv x env) i) (consEnv y (consEnv x' env) i) := by
    refine (show hEq x x' ≤ _ from le_iInf fun i => ?_) he
    rcases i with ⟨k, hk⟩
    cases k with
    | zero => exact (hEq_refl y).symm.le.trans' le_top
    | succ k' =>
      cases k' with
      | zero => exact le_rfl
      | succ k'' => exact (hEq_refl _).symm.le.trans' le_top
  exact eval_congr _ _ φ ⟨hc, hφ⟩

private theorem eval_axColl {n : ℕ} (φ : Formula (n + 2)) : eval Fin.elim0 (axColl φ) = ⊤ := by
  refine eval_closeAll _ fun env =>
    top_unique (le_iInf fun a => le_himp_iff.mpr fun p ⟨_, htot⟩ => ?_)
  cases a with
  | mk da ea va =>
    let domB := Σ i : da, {u : Ω // ∃ y : HSet, eval (consEnv y (consEnv (ea i) env)) φ = u}
    let elemB : domB → HSet := fun d => Classical.choose d.2.2
    let b : HSet := .mk domB elemB (fun _ => ⊤)
    have hren1 : ∀ y x : HSet,
        eval (consEnv y (consEnv x (consEnv (.mk da ea va) env))) (φ.rename skip1After1) =
          eval (consEnv y (consEnv x env)) φ := by
      intro y x; rw [eval_rename]; congr 1; funext k
      rcases k with ⟨k, hk⟩; cases k with | zero => rfl | succ k' => cases k' <;> rfl
    have hren2 : ∀ y x : HSet,
        eval (consEnv y (consEnv x (consEnv b (consEnv (.mk da ea va) env))))
          (φ.rename skip2After1) = eval (consEnv y (consEnv x env)) φ := by
      intro y x; rw [eval_rename]; congr 1; funext k
      rcases k with ⟨k, hk⟩; cases k with | zero => rfl | succ k' => cases k' <;> rfl
    refine mem_hEx b ?_
    have hsub : eval (consEnv (.mk da ea va) env) (.bAll 0 (.ex (φ.rename skip1After1))) ≤
        eval (consEnv b (consEnv (.mk da ea va) env))
          (.bAll 1 (.bEx 1 (φ.rename skip2After1))) := by
      refine le_iInf fun x => le_himp_iff.mpr fun q ⟨hqt, hxa⟩ => ?_
      rcases hMem_mk_iff.mp hxa with ⟨i, hvi, hxe⟩
      have hexq := mem_hMP (mem_hAll hqt (ea i)) (hMem_mk_iff.mpr ⟨i, hvi, mem_hEq_r q _⟩)
      rcases mem_hEx_e hexq with ⟨y, hy⟩
      rw [hren1] at hy
      let u : Ω := eval (consEnv y (consEnv (ea i) env)) φ
      let d : domB := ⟨i, ⟨u, ⟨y, rfl⟩⟩⟩
      have hspec : eval (consEnv (elemB d) (consEnv (ea i) env)) φ = u :=
        Classical.choose_spec d.2.2
      refine mem_hEx (elemB d) ⟨hMem_mk_iff.mpr ⟨d, trivial, mem_hEq_r q _⟩, ?_⟩
      rw [hren2]
      exact eval_congr1 env φ (mem_hEq_s hxe) (hspec.symm ▸ hy)
    exact hsub htot

private theorem eval_axRepl {n : ℕ} (φ : Formula (n + 2)) : eval Fin.elim0 (axRepl φ) = ⊤ := by
  refine eval_closeAll _ fun env =>
    top_unique (le_iInf fun a => le_himp_iff.mpr fun p ⟨_, hfun⟩ => ?_)
  cases a with
  | mk da ea va =>
    let domB := Σ i : da, {u : Ω // ∃ y : HSet, eval (consEnv y (consEnv (ea i) env)) φ = u}
    let elemB : domB → HSet := fun d => Classical.choose d.2.2
    let valB : domB → Ω := fun d =>
      ⨆ x : HSet, hMem x (.mk da ea va) ⊓ eval (consEnv (elemB d) (consEnv x env)) φ
    let b : HSet := .mk domB elemB valB
    have hrenS : ∀ z y x : HSet,
        eval (consEnv z (consEnv y (consEnv x (consEnv (.mk da ea va) env))))
          (φ.rename swapRepl) = eval (consEnv z (consEnv x env)) φ := by
      intro z y x; rw [eval_rename]; congr 1; funext k
      rcases k with ⟨k, hk⟩; cases k with | zero => rfl | succ k' => cases k' <;> rfl
    have hrenYX : ∀ y x : HSet,
        eval (consEnv x (consEnv y (consEnv b (consEnv (.mk da ea va) env))))
          (φ.rename swapYX2) = eval (consEnv y (consEnv x env)) φ := by
      intro y x; rw [eval_rename]; congr 1; funext k
      rcases k with ⟨k, hk⟩; cases k with | zero => rfl | succ k' => cases k' <;> rfl
    refine mem_hEx b ?_
    have hsub : eval (consEnv (.mk da ea va) env)
          (.bAll 0 (.ex (.and (φ.rename skip1After1)
            (.all (.imp (φ.rename swapRepl) (.eq 0 1)))))) ≤
        eval (consEnv b (consEnv (.mk da ea va) env))
          (.all (.iff (.mem 0 1) (.bEx 2 (φ.rename swapYX2)))) := by
      refine le_iInf fun y => hIff_pt (fun q _ hyb => ?_) (fun q hqf hyex => ?_)
      · rcases hMem_mk_iff.mp hyb with ⟨d, hvd, hye⟩
        rcases mem_hEx_e hvd with ⟨x, hxa, hphi⟩
        refine mem_hEx x ⟨hxa, ?_⟩
        rw [hrenYX]
        exact mem_eval_congr0 (mem_hEq_s hye) hphi
      · rcases mem_hEx_e hyex with ⟨x, hxa, hphi⟩
        rw [hrenYX] at hphi
        rcases hMem_mk_iff.mp hxa with ⟨i, hvi, hxe⟩
        have hphi_i : q ∈ eval (consEnv y (consEnv (ea i) env)) φ := eval_congr1 env φ hxe hphi
        let u : Ω := eval (consEnv y (consEnv (ea i) env)) φ
        let d : domB := ⟨i, ⟨u, ⟨y, rfl⟩⟩⟩
        have hspec : eval (consEnv (elemB d) (consEnv (ea i) env)) φ = u :=
          Classical.choose_spec d.2.2
        have hexq := mem_hMP (mem_hAll hqf (ea i)) (hMem_mk_iff.mpr ⟨i, hvi, mem_hEq_r q _⟩)
        rcases mem_hEx_e hexq with ⟨y0, _, huniq⟩
        have hy_y0 : q ∈ hEq y y0 :=
          mem_hMP (mem_hAll huniq y) (by rw [hrenS]; exact hphi_i)
        have hed_y0 : q ∈ hEq (elemB d) y0 :=
          mem_hMP (mem_hAll huniq (elemB d)) (by rw [hrenS, hspec]; exact hphi_i)
        refine hMem_mk_iff.mpr ⟨d, ?_, mem_hEq_t hy_y0 (mem_hEq_s hed_y0)⟩
        exact mem_hEx (ea i) ⟨hMem_mk_iff.mpr ⟨i, hvi, mem_hEq_r q _⟩, hspec.symm ▸ hphi_i⟩
    exact hsub hfun

private theorem eval_axEpsInd {n : ℕ} (φ : Formula (n + 1)) :
    eval Fin.elim0 (axEpsInd φ) = ⊤ := by
  refine eval_closeAll _ fun env => top_unique (le_himp_iff.mpr ?_)
  have hren : ∀ y x : HSet,
      eval (consEnv y (consEnv x env)) (φ.rename skip1After0) = eval (consEnv y env) φ := by
    intro y x; rw [eval_rename]; congr 1; funext k
    rcases k with ⟨k, hk⟩; cases k <;> rfl
  let H : Ω := eval env (.all (.imp (.bAll 0 (φ.rename skip1After0)) φ))
  have hstep : ∀ x : HSet, H ≤ eval (consEnv x env) φ := by
    intro x
    induction x with
    | mk dx ex vx ih =>
      intro p hp
      have hind := mem_hAll hp (.mk dx ex vx)
      have hprem : p ∈ eval (consEnv (.mk dx ex vx) env) (.bAll 0 (φ.rename skip1After0)) := by
        have hle : H ≤ eval (consEnv (.mk dx ex vx) env) (.bAll 0 (φ.rename skip1After0)) := by
          refine le_iInf fun y => le_himp_iff.mpr fun q ⟨hqH, hyx⟩ => ?_
          rw [hren]
          rcases hMem_mk_iff.mp hyx with ⟨i, _, hye⟩
          exact mem_eval_congr0 (mem_hEq_s hye) (ih i hqH)
        exact hle hp
      exact mem_hMP hind hprem
  exact le_trans inf_le_right (le_iInf hstep)

private theorem eval_izfAxiom {ψ : Formula 0} (h : ψ ∈ izfAxioms) : eval Fin.elim0 ψ = ⊤ := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl |
    ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact eval_axExt
  · exact eval_axEmpty
  · exact eval_axPair
  · exact eval_axUnion
  · exact eval_axInf
  · exact eval_axPow
  · exact eval_axSep _
  · exact eval_axColl _
  · exact eval_axRepl _
  · exact eval_axEpsInd _

private theorem eval_sound {n : ℕ} {Γ : List (Formula n)} {φ : Formula n}
    (hp : IProvable izfAxioms Γ φ) : ∀ env : Fin n → HSet, ctxVal env Γ ≤ eval env φ := by
  induction hp with
  | ax hax =>
    intro env
    rw [eval_rename]
    have : env ∘ Fin.elim0 = Fin.elim0 := funext fun i => i.elim0
    rw [this, eval_izfAxiom hax]
    exact le_top
  | hyp hm => intro env; exact ctxVal_mem hm
  | botElim _ ih => intro env; exact le_trans (ih env) bot_le
  | andIntro _ _ ih1 ih2 => intro env; exact le_inf (ih1 env) (ih2 env)
  | andElimL _ ih => intro env; exact le_trans (ih env) inf_le_left
  | andElimR _ ih => intro env; exact le_trans (ih env) inf_le_right
  | orIntroL _ ih => intro env; exact le_trans (ih env) le_sup_left
  | orIntroR _ ih => intro env; exact le_trans (ih env) le_sup_right
  | orElim _ _ _ ih1 ih2 ih3 =>
    intro env p hp
    rcases ih1 env hp with h1 | h2
    · exact ih2 env ⟨h1, hp⟩
    · exact ih3 env ⟨h2, hp⟩
  | impIntro _ ih =>
    intro env
    exact le_himp_iff.mpr fun p ⟨h1, h2⟩ => ih env ⟨h2, h1⟩
  | impElim _ _ ih1 ih2 => intro env p hp; exact mem_hMP (ih1 env hp) (ih2 env hp)
  | allIntro _ ih =>
    intro env
    refine le_iInf fun a => ?_
    have h := ih (consEnv a env)
    rwa [ctxVal_map_succ] at h
  | allElim y _ ih =>
    intro env p hp
    rw [eval_rename, env_comp_inst0]
    exact mem_hAll (ih env hp) (env y)
  | exIntro y _ ih =>
    intro env p hp
    have h := ih env hp
    rw [eval_rename, env_comp_inst0] at h
    exact mem_hEx (env y) h
  | exElim _ _ ih1 ih2 =>
    intro env p hp
    rcases mem_hEx_e (ih1 env hp) with ⟨a, ha⟩
    have h2 := ih2 (consEnv a env) ⟨ha, by rwa [ctxVal_map_succ]⟩
    rwa [eval_rename] at h2
  | eqRefl x => intro env p _; exact mem_hEq_r p (env x)
  | eqSubst x y φ _ _ ih1 ih2 =>
    intro env p hp
    have h1 := ih1 env hp
    have h2 := ih2 env hp
    rw [eval_rename, env_comp_inst0] at h2 ⊢
    exact mem_eval_congr0 h1 h2

/-! ### Section 4: Check-names for `ℕ`, arithmetic, and `ℚ` -/

private theorem mem_hPair_congr {p : SpaceX} {a b a' b' : HSet}
    (ha : p ∈ hEq a a') (hb : p ∈ hEq b b') : p ∈ hEq (hPair a b) (hPair a' b') := by
  have hle : hEq a a' ⊓ hEq b b' ≤ hEq (hPair a b) (hPair a' b') := by
    refine hExt_pt (fun z q ⟨hqa, hqb⟩ hz => ?_) (fun z q ⟨hqa, hqb⟩ hz => ?_)
    · rw [hMem_hPair] at hz ⊢
      exact hz.elim (fun h => Or.inl (mem_hEq_t h hqa)) (fun h => Or.inr (mem_hEq_t h hqb))
    · rw [hMem_hPair] at hz ⊢
      exact hz.elim (fun h => Or.inl (mem_hEq_t h (mem_hEq_s hqa)))
        (fun h => Or.inr (mem_hEq_t h (mem_hEq_s hqb)))
  exact hle ⟨ha, hb⟩

private theorem mem_hOrdPair_congr {p : SpaceX} {a b a' b' : HSet}
    (ha : p ∈ hEq a a') (hb : p ∈ hEq b b') : p ∈ hEq (hOrdPair a b) (hOrdPair a' b') :=
  mem_hPair_congr (mem_hPair_congr ha ha) (mem_hPair_congr ha hb)

private theorem mem_hPair_fst {p : SpaceX} {a b c d : HSet}
    (h : p ∈ hEq (hPair a b) (hPair c d)) :
    (p ∈ hEq a c ∨ p ∈ hEq a d) ∧ (p ∈ hEq b c ∨ p ∈ hEq b d) := by
  have ha : p ∈ hMem a (hPair c d) :=
    mem_hMem_r h (by rw [hMem_hPair]; exact Or.inl (mem_hEq_r p a))
  have hb : p ∈ hMem b (hPair c d) :=
    mem_hMem_r h (by rw [hMem_hPair]; exact Or.inr (mem_hEq_r p b))
  rw [hMem_hPair] at ha hb
  exact ⟨ha, hb⟩

private theorem mem_hSing_pair {p : SpaceX} {x a b : HSet}
    (h : p ∈ hEq (hPair x x) (hPair a b)) : p ∈ hEq x a ∧ p ∈ hEq x b := by
  rcases mem_hPair_fst (mem_hEq_s h) with ⟨ha | ha, hb | hb⟩ <;>
    exact ⟨mem_hEq_s ha, mem_hEq_s hb⟩

private theorem mem_hOrdPair_inj {p : SpaceX} {a b a' b' : HSet}
    (h : p ∈ hEq (hOrdPair a b) (hOrdPair a' b')) : p ∈ hEq a a' ∧ p ∈ hEq b b' := by
  have h' : p ∈ hEq (hPair (hPair a a) (hPair a b)) (hPair (hPair a' a') (hPair a' b')) := h
  have h1 := (mem_hPair_fst h').1
  have h2 := (mem_hPair_fst h').2
  have ha : p ∈ hEq a a' := by
    rcases h1 with hs | hs
    · exact (mem_hSing_pair hs).1
    · exact (mem_hSing_pair hs).1
  have hb : p ∈ hEq b b' := by
    rcases h2 with h2a | h2b
    · have hba' : p ∈ hEq b a' := mem_hEq_s (mem_hSing_pair (mem_hEq_s h2a)).2
      have hrev : p ∈ hEq (hPair a' b') (hPair a a) ∨ p ∈ hEq (hPair a' b') (hPair a b) :=
        (mem_hPair_fst (mem_hEq_s h')).2
      rcases hrev with hr1 | hr2
      · have hb'a : p ∈ hEq b' a := mem_hEq_s (mem_hSing_pair (mem_hEq_s hr1)).2
        exact mem_hEq_t hba' (mem_hEq_s (mem_hEq_t hb'a ha))
      · have hs : p ∈ hEq (hPair a' a') (hPair a' b') := mem_hEq_t (mem_hEq_s h2a) (mem_hEq_s hr2)
        have ha'b' : p ∈ hEq a' b' := (mem_hSing_pair hs).2
        exact mem_hEq_t hba' ha'b'
    · have h2b' : p ∈ hEq b a' ∨ p ∈ hEq b b' := (mem_hPair_fst h2b).2
      rcases h2b' with hba' | hbb'
      · have hs1 : p ∈ hEq (hPair a' a') (hPair a b) :=
          mem_hPair_congr (mem_hEq_s ha) (mem_hEq_s hba')
        have hs : p ∈ hEq (hPair a' a') (hPair a' b') := mem_hEq_t hs1 h2b
        exact mem_hEq_t hba' (mem_hSing_pair hs).2
      · exact hbb'
  exact ⟨ha, hb⟩

private theorem mem_hSucc_congr {p : SpaceX} {x y : HSet}
    (h : p ∈ hEq x y) : p ∈ hEq (hSucc x) (hSucc y) := by
  have hle : hEq x y ≤ hEq (hSucc x) (hSucc y) :=
    hExt_pt
      (fun z q hq hz => by
        rw [hMem_hSucc] at hz ⊢
        exact hz.elim (fun h1 => Or.inl (mem_hMem_r hq h1)) (fun h1 => Or.inr (mem_hEq_t h1 hq)))
      (fun z q hq hz => by
        rw [hMem_hSucc] at hz ⊢
        exact hz.elim (fun h1 => Or.inl (mem_hMem_r (mem_hEq_s hq) h1))
          (fun h1 => Or.inr (mem_hEq_t h1 (mem_hEq_s hq))))
  exact hle h

private theorem hMem_hNat_of_lt {m n : ℕ} (h : m < n) (p : SpaceX) :
    p ∈ hMem (hNat m) (hNat n) := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero m)
  | succ k ih =>
    change p ∈ hMem (hNat m) (hSucc (hNat k))
    rw [hMem_hSucc]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact Or.inl (ih hlt)
    · exact Or.inr (mem_hEq_r p _)

private theorem hMem_hNat_pt {p : SpaceX} {m n : ℕ} :
    p ∈ hMem (hNat m) (hNat n) ↔ m < n := by
  induction n generalizing m with
  | zero =>
    constructor
    · intro h; change p ∈ hMem (hNat m) hEmpty at h; rw [hMem_hEmpty] at h; exact False.elim h
    · intro h; exact absurd h (Nat.not_lt_zero m)
  | succ k ih =>
    constructor
    · intro h
      change p ∈ hMem (hNat m) (hSucc (hNat k)) at h
      rw [hMem_hSucc] at h
      rcases h with h1 | h2
      · exact Nat.lt_succ_of_lt (ih.mp h1)
      · by_contra hge
        have hkm : k < m := Nat.lt_of_succ_le (Nat.not_lt.mp hge)
        exact Nat.lt_irrefl k (ih.mp (mem_hMem_r h2 (hMem_hNat_of_lt hkm p)))
    · exact fun h => hMem_hNat_of_lt h p

private theorem hMem_hNat_iff (m n : ℕ) :
    hMem (hNat m) (hNat n) = if m < n then ⊤ else ⊥ := by
  apply SetLike.ext; intro p; rw [hMem_hNat_pt]; split_ifs with h <;> simp [h]

private theorem hEq_hNat_pt {p : SpaceX} {m n : ℕ} :
    p ∈ hEq (hNat m) (hNat n) ↔ m = n := by
  constructor
  · intro h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Nat.lt_irrefl m (hMem_hNat_pt.mp (mem_hMem_r (mem_hEq_s h) (hMem_hNat_of_lt hlt p)))
    · exact Nat.lt_irrefl n (hMem_hNat_pt.mp (mem_hMem_r h (hMem_hNat_of_lt hgt p)))
  · rintro rfl; exact mem_hEq_r p _

private theorem hEq_hNat_iff (m n : ℕ) :
    hEq (hNat m) (hNat n) = if m = n then ⊤ else ⊥ := by
  apply SetLike.ext; intro p; rw [hEq_hNat_pt]; split_ifs with h <;> simp [h]

private theorem hMem_hNat_cases {p : SpaceX} {x : HSet} {d : ℕ}
    (h : p ∈ hMem x (hNat d)) : ∃ i < d, p ∈ hEq x (hNat i) := by
  induction d with
  | zero => change p ∈ hMem x hEmpty at h; rw [hMem_hEmpty] at h; exact False.elim h
  | succ k ih =>
    change p ∈ hMem x (hSucc (hNat k)) at h
    rw [hMem_hSucc] at h
    rcases h with h1 | h2
    · rcases ih h1 with ⟨i, hi, he⟩; exact ⟨i, Nat.lt_succ_of_lt hi, he⟩
    · exact ⟨k, Nat.lt_succ_self k, h2⟩

private theorem eval_isEmpty {n : ℕ} (env : Fin n → HSet) (x : Fin n) :
    eval env (isEmpty x) = hEq (env x) hEmpty := by
  apply le_antisymm
  · exact hExt_pt (fun z p hp hz => False.elim (mem_hMP (mem_hAll hp z) hz))
      (fun z p _ hz => by rw [hMem_hEmpty] at hz; exact False.elim hz)
  · refine le_iInf fun z => le_himp_iff.mpr fun p ⟨hp, hz⟩ => ?_
    have := mem_hMem_r hp hz; rwa [hMem_hEmpty] at this

private theorem eval_isPair {n : ℕ} (env : Fin n → HSet) (x a b : Fin n) :
    eval env (isPair x a b) = hEq (env x) (hPair (env a) (env b)) := by
  apply le_antisymm
  · refine hExt_pt (fun z p hp hz => ?_) (fun z p hp hz => ?_)
    · rw [hMem_hPair]; exact mem_hMP (mem_hAll hp z).1 hz
    · rw [hMem_hPair] at hz; exact mem_hMP (mem_hAll hp z).2 hz
  · refine le_iInf fun z => hIff_pt (fun p hp hz => ?_) (fun p hp hz => ?_)
    · change p ∈ hEq z (env a) ⊔ hEq z (env b); rw [← hMem_hPair]; exact mem_hMem_r hp hz
    · change p ∈ hEq z (env a) ⊔ hEq z (env b) at hz; rw [← hMem_hPair] at hz
      exact mem_hMem_r (mem_hEq_s hp) hz

private theorem eval_isSucc {n : ℕ} (env : Fin n → HSet) (s x : Fin n) :
    eval env (isSucc s x) = hEq (env s) (hSucc (env x)) := by
  apply le_antisymm
  · refine hExt_pt (fun z p hp hz => ?_) (fun z p hp hz => ?_)
    · rw [hMem_hSucc]; exact mem_hMP (mem_hAll hp z).1 hz
    · rw [hMem_hSucc] at hz; exact mem_hMP (mem_hAll hp z).2 hz
  · refine le_iInf fun z => hIff_pt (fun p hp hz => ?_) (fun p hp hz => ?_)
    · change p ∈ hMem z (env x) ⊔ hEq z (env x); rw [← hMem_hSucc]; exact mem_hMem_r hp hz
    · change p ∈ hMem z (env x) ⊔ hEq z (env x) at hz; rw [← hMem_hSucc] at hz
      exact mem_hMem_r (mem_hEq_s hp) hz

private theorem eval_isOrdPair {n : ℕ} (env : Fin n → HSet) (x a b : Fin n) :
    eval env (isOrdPair x a b) = hEq (env x) (hOrdPair (env a) (env b)) := by
  ext p
  constructor
  · intro h
    rcases mem_hEx_e h with ⟨s1, h⟩
    rcases mem_hEx_e h with ⟨s2, h1, h2, h3⟩
    rw [eval_isPair] at h1 h2 h3
    exact mem_hEq_t h3 (mem_hPair_congr h1 h2)
  · intro h
    refine mem_hEx (hPair (env a) (env a)) (mem_hEx (hPair (env a) (env b)) ⟨?_, ?_, ?_⟩)
    · rw [eval_isPair]; exact mem_hEq_r p _
    · rw [eval_isPair]; exact mem_hEq_r p _
    · rw [eval_isPair]; exact h

private theorem eval_isInOrdPair {n : ℕ} (env : Fin n → HSet) (f a b : Fin n) :
    eval env (isInOrdPair f a b) = hMem (hOrdPair (env a) (env b)) (env f) := by
  ext p
  constructor
  · intro h
    rcases mem_hEx_e h with ⟨x, h1, h2⟩
    rw [eval_isOrdPair] at h2
    exact mem_hMem_l h2 h1
  · intro h
    refine mem_hEx (hOrdPair (env a) (env b)) ⟨h, ?_⟩
    rw [eval_isOrdPair]; exact mem_hEq_r p _

private theorem eval_isOne {n : ℕ} (env : Fin n → HSet) (o : Fin n) :
    eval env (isOne o) = hEq (env o) (hNat 1) := by
  ext p
  constructor
  · intro h
    rcases mem_hEx_e h with ⟨z, h1, h2⟩
    rw [eval_isEmpty] at h1; rw [eval_isSucc] at h2
    exact mem_hEq_t h2 (mem_hSucc_congr h1)
  · intro h
    refine mem_hEx hEmpty ⟨?_, ?_⟩
    · rw [eval_isEmpty]; exact mem_hEq_r p _
    · rw [eval_isSucc]; exact h

private theorem eval_isTwo {n : ℕ} (env : Fin n → HSet) (t : Fin n) :
    eval env (isTwo t) = hEq (env t) (hPair (hNat 0) (hNat 1)) := by
  ext p
  constructor
  · intro h
    rcases mem_hEx_e h with ⟨z, h⟩
    rcases mem_hEx_e h with ⟨o, h1, h2, h3⟩
    rw [eval_isEmpty] at h1; rw [eval_isSucc] at h2; rw [eval_isPair] at h3
    exact mem_hEq_t h3 (mem_hPair_congr h1 (mem_hEq_t h2 (mem_hSucc_congr h1)))
  · intro h
    refine mem_hEx hEmpty (mem_hEx (hSucc hEmpty) ⟨?_, ?_, ?_⟩)
    · rw [eval_isEmpty]; exact mem_hEq_r p _
    · rw [eval_isSucc]; exact mem_hEq_r p _
    · rw [eval_isPair]; exact h

private theorem hOmega_le_inductive {p : SpaceX} {n : ℕ} {env : Fin n → HSet} {w : Fin n}
    (hind : p ∈ eval env (isInductive w)) (k : ℕ) : p ∈ hMem (hNat k) (env w) := by
  induction k with
  | zero =>
    rcases mem_hEx_e hind.1 with ⟨e, hew, he0⟩
    rw [eval_isEmpty] at he0
    exact mem_hMem_l he0 hew
  | succ k ih =>
    rcases mem_hEx_e (mem_hMP (mem_hAll hind.2 (hNat k)) ih) with ⟨s, hsw, hsk⟩
    rw [eval_isSucc] at hsk
    exact mem_hMem_l hsk hsw

private theorem eval_isOmega {n : ℕ} (env : Fin n → HSet) (w : Fin n) :
    eval env (isOmega w) = hEq (env w) hOmega := by
  apply le_antisymm
  · refine hExt_pt (fun z p hp hzw => ?_) (fun z p hp hzo => ?_)
    · have hsub := mem_hMP (mem_hAll hp.2 hOmega)
        (by rw [eval_isInductive_hOmega _ 0 rfl]; trivial)
      exact mem_hMP (mem_hAll hsub z) hzw
    · rcases hMem_hOmega_pt.mp hzo with ⟨k, hzk⟩
      exact mem_hMem_l (mem_hEq_s hzk) (hOmega_le_inductive hp.1 k)
  · intro p hp
    have hrew : eval env (isOmega w) = eval (consEnv (env w) env) (isOmega 0) := by
      have := eval_rename (inst0 w) env (isOmega 0)
      rw [env_comp_inst0] at this; exact this.symm
    rw [hrew]
    refine mem_eval_congr0 (mem_hEq_s hp) ?_
    refine ⟨by rw [eval_isInductive_hOmega _ 0 rfl]; trivial, ?_⟩
    have hle : (⊤ : Ω) ≤ eval (consEnv hOmega env) (.all (.imp (isInductive 0) (isSub 1 0))) := by
      refine le_iInf fun y => le_himp_iff.mpr fun q ⟨_, hy⟩ => ?_
      have hsub : eval (consEnv y (consEnv hOmega env)) (isInductive 0) ≤
          eval (consEnv y (consEnv hOmega env)) (isSub 1 0) := by
        refine le_iInf fun z => le_himp_iff.mpr fun r ⟨hry, hzo⟩ => ?_
        rcases hMem_hOmega_pt.mp hzo with ⟨k, hzk⟩
        exact mem_hMem_l (mem_hEq_s hzk) (hOmega_le_inductive hry k)
      exact hsub hy
    exact hle trivial

private def hGraph (m : ℕ) (g : ℕ → ℕ) : HSet :=
  .mk (Fin m) (fun i => hOrdPair (hNat i.val) (hNat (g i.val))) (fun _ => ⊤)

private theorem hMem_hGraph_pt {p : SpaceX} {m : ℕ} {g : ℕ → ℕ} {x : HSet} :
    p ∈ hMem x (hGraph m g) ↔ ∃ i : Fin m, p ∈ hEq x (hOrdPair (hNat i.val) (hNat (g i.val))) := by
  unfold hGraph
  rw [hMem_mk_iff]
  exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, trivial, h⟩⟩

private theorem hMem_hGraph_of {m : ℕ} {g : ℕ → ℕ} {a b : ℕ} (ha : a < m) (hb : g a = b)
    (p : SpaceX) : p ∈ hMem (hOrdPair (hNat a) (hNat b)) (hGraph m g) :=
  hMem_hGraph_pt.mpr ⟨⟨a, ha⟩, hb ▸ mem_hEq_r p _⟩

private theorem eval_isFunc_hGraph {k : ℕ} (env : Fin k → HSet) (f a b : Fin k)
    (m : ℕ) (g : ℕ → ℕ) (hf : env f = hGraph m g) (ha : env a = hNat m) (hb : env b = hOmega) :
    eval env (isFunc f a b) = ⊤ := by
  apply top_unique
  refine le_inf ?_ (le_inf ?_ ?_)
  · refine le_iInf fun z => le_himp_iff.mpr fun p ⟨_, hz⟩ => ?_
    change p ∈ hMem z (env f) at hz; rw [hf] at hz
    rcases hMem_hGraph_pt.mp hz with ⟨i, hzi⟩
    refine mem_hEx (hNat i.val)
      ⟨by change p ∈ hMem _ (env a); rw [ha]; exact hMem_hNat_of_lt i.isLt p,
        mem_hEx (hNat (g i.val))
          ⟨by change p ∈ hMem _ (env b); rw [hb]; exact hMem_hOmega_nat p _, ?_⟩⟩
    rw [eval_isOrdPair]; exact hzi
  · refine le_iInf fun x => le_himp_iff.mpr fun p ⟨_, hx⟩ => ?_
    change p ∈ hMem x (env a) at hx; rw [ha] at hx
    rcases hMem_hNat_cases hx with ⟨i, hi, hxi⟩
    refine mem_hEx (hNat (g i))
      ⟨by change p ∈ hMem _ (env b); rw [hb]; exact hMem_hOmega_nat p _, ?_⟩
    rw [eval_isInOrdPair]; change p ∈ hMem _ (env f); rw [hf]
    exact mem_hMem_l (mem_hOrdPair_congr (mem_hEq_s hxi) (mem_hEq_r p _)) (hMem_hGraph_of hi rfl p)
  · refine le_iInf fun x => le_himp_iff.mpr (le_iInf fun y1 => le_himp_iff.mpr
      (le_iInf fun y2 => le_himp_iff.mpr (le_himp_iff.mpr fun p ⟨_, h1, h2⟩ => ?_)))
    rw [eval_isInOrdPair] at h1 h2
    change p ∈ hMem _ (env f) at h1 h2; rw [hf] at h1 h2
    rcases hMem_hGraph_pt.mp h1 with ⟨i, hi⟩
    rcases hMem_hGraph_pt.mp h2 with ⟨j, hj⟩
    rcases mem_hOrdPair_inj hi with ⟨hxi, hy1⟩
    rcases mem_hOrdPair_inj hj with ⟨hxj, hy2⟩
    have hij : i.val = j.val := hEq_hNat_pt.mp (mem_hEq_t (mem_hEq_s hxi) hxj)
    exact mem_hEq_t hy1 (hij ▸ mem_hEq_s hy2)

private theorem mem_hFunc_unique {p : SpaceX} {k : ℕ} {env : Fin k → HSet} {f a b : Fin k}
    {x y1 y2 : HSet} (hf : p ∈ eval env (isFunc f a b))
    (hx : p ∈ hMem x (env a)) (hy1 : p ∈ hMem y1 (env b)) (hy2 : p ∈ hMem y2 (env b))
    (h1 : p ∈ hMem (hOrdPair x y1) (env f)) (h2 : p ∈ hMem (hOrdPair x y2) (env f)) :
    p ∈ hEq y1 y2 := by
  have hu := mem_hMP (mem_hAll (mem_hMP (mem_hAll (mem_hMP (mem_hAll hf.2.2 x) hx) y1) hy1) y2) hy2
  exact mem_hMP hu ⟨by rwa [eval_isInOrdPair], by rwa [eval_isInOrdPair]⟩

private theorem eval_isAdd_hNat {n : ℕ} (env : Fin n → HSet) (w x y z : Fin n)
    (a b c : ℕ) (hw : env w = hOmega) (hx : env x = hNat a) (hy : env y = hNat b)
    (hz : env z = hNat c) :
    eval env (isAdd w x y z) = if a + b = c then ⊤ else ⊥ := by
  ext p
  constructor
  · intro h
    rcases mem_hEx_e h with ⟨sy, hsy, hfex⟩
    rw [eval_isSucc] at hsy
    change p ∈ hEq sy (hSucc (env y)) at hsy; rw [hy] at hsy
    rcases mem_hEx_e hfex with ⟨f, hfn, hbase, hstep, hevalY⟩
    rw [eval_isInOrdPair] at hevalY
    change p ∈ hMem (hOrdPair (env y) (env z)) f at hevalY
    rw [hy, hz] at hevalY
    have h0 : p ∈ hMem (hOrdPair (hNat 0) (hNat a)) f := by
      rcases mem_hEx_e hbase with ⟨z0, hz0, hm0⟩
      rw [eval_isEmpty] at hz0; rw [eval_isInOrdPair] at hm0
      change p ∈ hMem (hOrdPair z0 (env x)) f at hm0; rw [hx] at hm0
      exact mem_hMem_l (mem_hOrdPair_congr hz0 (mem_hEq_r p _)) hm0
    have hind : ∀ j ≤ b, p ∈ hMem (hOrdPair (hNat j) (hNat (a + j))) f := by
      intro j hj
      induction j with
      | zero => exact h0
      | succ j ih =>
        have h1 := mem_hMP (mem_hAll hstep (hNat j))
          (by change p ∈ hMem _ (env y); rw [hy]; exact hMem_hNat_of_lt hj p)
        have h2 := mem_hMP (mem_hAll h1 (hNat (j + 1)))
          (by change p ∈ hMem _ (env w); rw [hw]; exact hMem_hOmega_nat p _)
        have h3 := mem_hMP h2 (by rw [eval_isSucc]; exact mem_hEq_r p _)
        have h4 := mem_hMP (mem_hAll h3 (hNat (a + j)))
          (by change p ∈ hMem _ (env w); rw [hw]; exact hMem_hOmega_nat p _)
        have h5 := mem_hMP (mem_hAll h4 (hNat (a + j + 1)))
          (by change p ∈ hMem _ (env w); rw [hw]; exact hMem_hOmega_nat p _)
        have h6 := mem_hMP h5 (by rw [eval_isSucc]; exact mem_hEq_r p _)
        have h7 := mem_hMP h6 (by rw [eval_isInOrdPair]; exact ih (Nat.le_of_lt hj))
        rwa [eval_isInOrdPair] at h7
    have heq : p ∈ hEq (hNat (a + b)) (hNat c) :=
      mem_hFunc_unique (f := 0) (a := 1) (b := w.succ.succ) hfn
        (mem_hMem_r (mem_hEq_s hsy) (hMem_hNat_of_lt (Nat.lt_succ_self b) p))
        (by change p ∈ hMem _ (env w); rw [hw]; exact hMem_hOmega_nat p _)
        (by change p ∈ hMem _ (env w); rw [hw]; exact hMem_hOmega_nat p _)
        (hind b (Nat.le_refl b)) hevalY
    rw [if_pos (hEq_hNat_pt.mp heq)]; trivial
  · intro h
    by_cases he : a + b = c
    · let g : ℕ → ℕ := fun j => a + j
      refine mem_hEx (hNat (b + 1)) ⟨?_, mem_hEx (hGraph (b + 1) g) ⟨?_, ?_, ?_, ?_⟩⟩
      · rw [eval_isSucc]; change p ∈ hEq (hNat (b + 1)) (hSucc (env y))
        rw [hy]; exact mem_hEq_r p _
      · rw [eval_isFunc_hGraph _ 0 (Fin.succ 0) w.succ.succ (b + 1) g rfl rfl hw]; trivial
      · refine mem_hEx (hNat 0) ⟨by rw [eval_isEmpty]; exact mem_hEq_r p _, ?_⟩
        rw [eval_isInOrdPair]; change p ∈ hMem (hOrdPair (hNat 0) (env x)) (hGraph (b + 1) g)
        rw [hx]; exact hMem_hGraph_of (Nat.zero_lt_succ b) (Nat.add_zero a) p
      · refine (show (⊤ : Ω) ≤ _ from
          le_iInf fun k => le_himp_iff.mpr (le_iInf fun sk => le_himp_iff.mpr
            (le_himp_iff.mpr (le_iInf fun v => le_himp_iff.mpr (le_iInf fun sv =>
              le_himp_iff.mpr (le_himp_iff.mpr (le_himp_iff.mpr fun q hq => by
                have hk : q ∈ hMem k (env y) := hq.1.1.1.1.1.1.2
                have hsk := hq.1.1.1.1.2
                have hsv := hq.1.2
                have hkv := hq.2
                rw [hy] at hk
                rcases hMem_hNat_cases hk with ⟨i, hi, hki⟩
                rw [eval_isSucc] at hsk hsv
                rw [eval_isInOrdPair] at hkv ⊢
                rcases hMem_hGraph_pt.mp hkv with ⟨j, hj⟩
                rcases mem_hOrdPair_inj hj with ⟨hkj, hvj⟩
                have hij : i = j.val := hEq_hNat_pt.mp (mem_hEq_t (mem_hEq_s hki) hkj)
                have hsk' : q ∈ hEq sk (hNat (i + 1)) := mem_hEq_t hsk (mem_hSucc_congr hki)
                have hsv' : q ∈ hEq sv (hNat (a + (i + 1))) :=
                  mem_hEq_t hsv (mem_hSucc_congr (hij ▸ hvj))
                exact mem_hMem_l (mem_hOrdPair_congr (mem_hEq_s hsk') (mem_hEq_s hsv'))
                  (hMem_hGraph_of (Nat.succ_lt_succ hi) rfl q)))))))) trivial
      · rw [eval_isInOrdPair]; change p ∈ hMem (hOrdPair (env y) (env z)) (hGraph (b + 1) g)
        rw [hy, hz]; exact hMem_hGraph_of (Nat.lt_succ_self b) he p
    · rw [if_neg he] at h; exact False.elim h

private theorem eval_isMul_hNat {n : ℕ} (env : Fin n → HSet) (w x y z : Fin n)
    (a b c : ℕ) (hw : env w = hOmega) (hx : env x = hNat a) (hy : env y = hNat b)
    (hz : env z = hNat c) :
    eval env (isMul w x y z) = if a * b = c then ⊤ else ⊥ := by
  ext p
  constructor
  · intro h
    rcases mem_hEx_e h with ⟨sy, hsy, hfex⟩
    rw [eval_isSucc] at hsy
    change p ∈ hEq sy (hSucc (env y)) at hsy; rw [hy] at hsy
    rcases mem_hEx_e hfex with ⟨f, hfn, hbase, hstep, hevalY⟩
    rw [eval_isInOrdPair] at hevalY
    change p ∈ hMem (hOrdPair (env y) (env z)) f at hevalY
    rw [hy, hz] at hevalY
    have h0 : p ∈ hMem (hOrdPair (hNat 0) (hNat 0)) f := by
      rcases mem_hEx_e hbase with ⟨z0, hz0, hm0⟩
      rw [eval_isEmpty] at hz0; rw [eval_isInOrdPair] at hm0
      exact mem_hMem_l (mem_hOrdPair_congr hz0 hz0) hm0
    have hind : ∀ j ≤ b, p ∈ hMem (hOrdPair (hNat j) (hNat (a * j))) f := by
      intro j hj
      induction j with
      | zero => exact h0
      | succ j ih =>
        have h1 := mem_hMP (mem_hAll hstep (hNat j))
          (by change p ∈ hMem _ (env y); rw [hy]; exact hMem_hNat_of_lt hj p)
        have h2 := mem_hMP (mem_hAll h1 (hNat (j + 1)))
          (by change p ∈ hMem _ (env w); rw [hw]; exact hMem_hOmega_nat p _)
        have h3 := mem_hMP h2 (by rw [eval_isSucc]; exact mem_hEq_r p _)
        have h4 := mem_hMP (mem_hAll h3 (hNat (a * j)))
          (by change p ∈ hMem _ (env w); rw [hw]; exact hMem_hOmega_nat p _)
        have h5 := mem_hMP (mem_hAll h4 (hNat (a * j + a)))
          (by change p ∈ hMem _ (env w); rw [hw]; exact hMem_hOmega_nat p _)
        have h6 := mem_hMP h5 (by
          rw [eval_isAdd_hNat _ _ _ _ _ (a * j) a (a * j + a) (by exact hw) rfl
            (by exact hx) rfl, if_pos rfl]
          trivial)
        have h7 := mem_hMP h6 (by rw [eval_isInOrdPair]; exact ih (Nat.le_of_lt hj))
        rwa [eval_isInOrdPair] at h7
    have heq : p ∈ hEq (hNat (a * b)) (hNat c) :=
      mem_hFunc_unique (f := 0) (a := 1) (b := w.succ.succ) hfn
        (mem_hMem_r (mem_hEq_s hsy) (hMem_hNat_of_lt (Nat.lt_succ_self b) p))
        (by change p ∈ hMem _ (env w); rw [hw]; exact hMem_hOmega_nat p _)
        (by change p ∈ hMem _ (env w); rw [hw]; exact hMem_hOmega_nat p _)
        (hind b (Nat.le_refl b)) hevalY
    rw [if_pos (hEq_hNat_pt.mp heq)]; trivial
  · intro h
    by_cases he : a * b = c
    · let g : ℕ → ℕ := fun j => a * j
      refine mem_hEx (hNat (b + 1)) ⟨?_, mem_hEx (hGraph (b + 1) g) ⟨?_, ?_, ?_, ?_⟩⟩
      · rw [eval_isSucc]; change p ∈ hEq (hNat (b + 1)) (hSucc (env y))
        rw [hy]; exact mem_hEq_r p _
      · rw [eval_isFunc_hGraph _ 0 (Fin.succ 0) w.succ.succ (b + 1) g rfl rfl hw]; trivial
      · refine mem_hEx (hNat 0) ⟨by rw [eval_isEmpty]; exact mem_hEq_r p _, ?_⟩
        rw [eval_isInOrdPair]; exact hMem_hGraph_of (Nat.zero_lt_succ b) (Nat.mul_zero a) p
      · refine (show (⊤ : Ω) ≤ _ from
          le_iInf fun k => le_himp_iff.mpr (le_iInf fun sk => le_himp_iff.mpr
            (le_himp_iff.mpr (le_iInf fun v => le_himp_iff.mpr (le_iInf fun sv =>
              le_himp_iff.mpr (le_himp_iff.mpr (le_himp_iff.mpr fun q hq => by
                have hk : q ∈ hMem k (env y) := hq.1.1.1.1.1.1.2
                have hsk := hq.1.1.1.1.2
                have hsv_w : q ∈ hMem sv (env w) := hq.1.1.2
                have hadd := hq.1.2
                have hkv := hq.2
                rw [hy] at hk
                rcases hMem_hNat_cases hk with ⟨i, hi, hki⟩
                rw [eval_isSucc] at hsk
                rw [eval_isInOrdPair] at hkv ⊢
                rcases hMem_hGraph_pt.mp hkv with ⟨j, hj⟩
                rcases mem_hOrdPair_inj hj with ⟨hkj, hvj⟩
                have hij : i = j.val := hEq_hNat_pt.mp (mem_hEq_t (mem_hEq_s hki) hkj)
                have hv : q ∈ hEq v (hNat (a * i)) := hij ▸ hvj
                rw [hw] at hsv_w
                rcases hMem_hOmega_pt.mp hsv_w with ⟨m, hsvm⟩
                have hadd' : q ∈ eval (consEnv (hNat m) (consEnv (hNat (a * i))
                    (consEnv sk (consEnv k (consEnv (hGraph (b + 1) g)
                      (consEnv (hNat (b + 1)) env))))))
                    (isAdd w.succ.succ.succ.succ.succ.succ 1
                      x.succ.succ.succ.succ.succ.succ 0) :=
                  eval_congr1 _ _ hv (mem_eval_congr0 hsvm hadd)
                rw [eval_isAdd_hNat _ _ _ _ _ (a * i) a m (by exact hw) rfl
                  (by exact hx) rfl] at hadd'
                by_cases hm : a * i + a = m
                · have hsk' : q ∈ hEq sk (hNat (i + 1)) := mem_hEq_t hsk (mem_hSucc_congr hki)
                  have hsv' : q ∈ hEq sv (hNat (a * (i + 1))) := by rwa [Nat.mul_succ, hm]
                  exact mem_hMem_l (mem_hOrdPair_congr (mem_hEq_s hsk') (mem_hEq_s hsv'))
                    (hMem_hGraph_of (Nat.succ_lt_succ hi) rfl q)
                · rw [if_neg hm] at hadd'; exact False.elim hadd'))))))) trivial
      · rw [eval_isInOrdPair]; change p ∈ hMem (hOrdPair (env y) (env z)) (hGraph (b + 1) g)
        rw [hy, hz]; exact hMem_hGraph_of (Nat.lt_succ_self b) he p
    · rw [if_neg he] at h; exact False.elim h

/-! #### Check-names for `ℚ` -/

private abbrev RatRep := (ℕ × ℕ) × ℕ

private def toRat (t : RatRep) : ℚ :=
  ((t.1.1 : ℚ) - (t.1.2 : ℚ)) / ((t.2 : ℚ) + 1)

private theorem toRat_eq_iff (t1 t2 : RatRep) :
    toRat t1 = toRat t2 ↔
      t1.1.1 * (t2.2 + 1) + t2.1.2 * (t1.2 + 1) =
        t2.1.1 * (t1.2 + 1) + t1.1.2 * (t2.2 + 1) := by
  unfold toRat
  have h1 : (0 : ℚ) < (t1.2 : ℚ) + 1 := by positivity
  have h2 : (0 : ℚ) < (t2.2 : ℚ) + 1 := by positivity
  rw [div_eq_div_iff h1.ne' h2.ne']
  constructor <;> intro h
  · have hq : ((t1.1.1 * (t2.2 + 1) + t2.1.2 * (t1.2 + 1) : ℕ) : ℚ) =
        ((t2.1.1 * (t1.2 + 1) + t1.1.2 * (t2.2 + 1) : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast hq
  · have hq : ((t1.1.1 * (t2.2 + 1) + t2.1.2 * (t1.2 + 1) : ℕ) : ℚ) =
        ((t2.1.1 * (t1.2 + 1) + t1.1.2 * (t2.2 + 1) : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at hq; linarith

private theorem toRat_lt_iff (t1 t2 : RatRep) :
    toRat t1 < toRat t2 ↔
      t1.1.1 * (t2.2 + 1) + t2.1.2 * (t1.2 + 1) <
        t2.1.1 * (t1.2 + 1) + t1.1.2 * (t2.2 + 1) := by
  unfold toRat
  have h1 : (0 : ℚ) < (t1.2 : ℚ) + 1 := by positivity
  have h2 : (0 : ℚ) < (t2.2 : ℚ) + 1 := by positivity
  rw [div_lt_div_iff₀ h1 h2]
  constructor <;> intro h
  · have hq : ((t1.1.1 * (t2.2 + 1) + t2.1.2 * (t1.2 + 1) : ℕ) : ℚ) <
        ((t2.1.1 * (t1.2 + 1) + t1.1.2 * (t2.2 + 1) : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast hq
  · have hq : ((t1.1.1 * (t2.2 + 1) + t2.1.2 * (t1.2 + 1) : ℕ) : ℚ) <
        ((t2.1.1 * (t1.2 + 1) + t1.1.2 * (t2.2 + 1) : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at hq; linarith

private theorem toRat_surj (q : ℚ) : ∃ t : RatRep, toRat t = q := by
  refine ⟨((q.num.toNat, (-q.num).toNat), q.den - 1), ?_⟩
  unfold toRat
  have hden : ((q.den - 1 : ℕ) : ℚ) + 1 = (q.den : ℚ) := by
    have : (q.den - 1 : ℕ) + 1 = q.den := Nat.sub_add_cancel q.den_pos
    exact_mod_cast this
  have hnum : (q.num.toNat : ℚ) - ((-q.num).toNat : ℚ) = (q.num : ℚ) := by
    have hi : (q.num.toNat : ℤ) - ((-q.num).toNat : ℤ) = q.num := by omega
    exact_mod_cast hi
  rw [hden, hnum, Rat.num_div_den]

private def hRatRep (t : RatRep) : HSet :=
  hOrdPair (hOrdPair (hNat t.1.1) (hNat t.1.2)) (hNat t.2)

private theorem hEq_hRatRep_pt {p : SpaceX} {t1 t2 : RatRep} :
    p ∈ hEq (hRatRep t1) (hRatRep t2) ↔ t1 = t2 := by
  constructor
  · intro h
    rcases mem_hOrdPair_inj h with ⟨h12, hc⟩
    rcases mem_hOrdPair_inj h12 with ⟨ha, hb⟩
    exact Prod.ext (Prod.ext (hEq_hNat_pt.mp ha) (hEq_hNat_pt.mp hb)) (hEq_hNat_pt.mp hc)
  · rintro rfl; exact mem_hEq_r p _

private def hRatClass (q : ℚ) : HSet :=
  .mk {t : RatRep // toRat t = q} (fun t => hRatRep t.val) (fun _ => ⊤)

private theorem hMem_hRatClass_pt {p : SpaceX} {x : HSet} {q : ℚ} :
    p ∈ hMem x (hRatClass q) ↔ ∃ t : RatRep, toRat t = q ∧ p ∈ hEq x (hRatRep t) := by
  unfold hRatClass; rw [hMem_mk_iff]
  exact ⟨fun ⟨⟨t, ht⟩, _, h⟩ => ⟨t, ht, h⟩, fun ⟨t, ht, h⟩ => ⟨⟨t, ht⟩, trivial, h⟩⟩

private theorem hMem_hRatClass_rep_pt {p : SpaceX} {t : RatRep} {q : ℚ} :
    p ∈ hMem (hRatRep t) (hRatClass q) ↔ toRat t = q := by
  rw [hMem_hRatClass_pt]
  constructor
  · rintro ⟨s, hs, he⟩; rwa [hEq_hRatRep_pt.mp he]
  · intro h; exact ⟨t, h, mem_hEq_r p _⟩

private theorem hEq_hRatClass_pt {p : SpaceX} {q1 q2 : ℚ} :
    p ∈ hEq (hRatClass q1) (hRatClass q2) ↔ q1 = q2 := by
  constructor
  · intro h
    rcases toRat_surj q1 with ⟨t, ht⟩
    have hm := mem_hMem_r h (hMem_hRatClass_rep_pt.mpr ht)
    exact ht.symm.trans (hMem_hRatClass_rep_pt.mp hm)
  · rintro rfl; exact mem_hEq_r p _

private def hRatSet : HSet :=
  .mk ℚ hRatClass (fun _ => ⊤)

private theorem hMem_hRatSet_pt {p : SpaceX} {x : HSet} :
    p ∈ hMem x hRatSet ↔ ∃ q : ℚ, p ∈ hEq x (hRatClass q) := by
  unfold hRatSet; rw [hMem_mk_iff]
  exact ⟨fun ⟨q, _, h⟩ => ⟨q, h⟩, fun ⟨q, h⟩ => ⟨q, trivial, h⟩⟩

private theorem hMem_hRatSet_q (p : SpaceX) (q : ℚ) : p ∈ hMem (hRatClass q) hRatSet :=
  hMem_hRatSet_pt.mpr ⟨q, mem_hEq_r p _⟩

private theorem eval_isTriple {n : ℕ} (env : Fin n → HSet) (t a b c : Fin n) :
    eval env (isTriple t a b c) = hEq (env t) (hOrdPair (hOrdPair (env a) (env b)) (env c)) := by
  ext p
  constructor
  · intro h
    rcases mem_hEx_e h with ⟨ab, h1, h2⟩
    rw [eval_isOrdPair] at h1 h2
    exact mem_hEq_t h2 (mem_hOrdPair_congr h1 (mem_hEq_r p _))
  · intro h
    refine mem_hEx (hOrdPair (env a) (env b)) ⟨?_, ?_⟩
    · rw [eval_isOrdPair]; exact mem_hEq_r p _
    · rw [eval_isOrdPair]; exact h

private theorem eval_isRatRep_pt {p : SpaceX} {n : ℕ} {env : Fin n → HSet} {w t : Fin n}
    (hw : env w = hOmega) :
    p ∈ eval env (isRatRep w t) ↔ ∃ r : RatRep, p ∈ hEq (env t) (hRatRep r) := by
  constructor
  · intro h
    rcases mem_hEx_e h with ⟨a, ha, h⟩
    rcases mem_hEx_e h with ⟨b, hb, h⟩
    rcases mem_hEx_e h with ⟨c, hc, h⟩
    rcases mem_hEx_e h with ⟨ab, hab, ht⟩
    change p ∈ hMem a (env w) at ha; change p ∈ hMem b (env w) at hb
    change p ∈ hMem c (env w) at hc
    rw [hw, hMem_hOmega_pt] at ha hb hc
    rcases ha with ⟨na, ha⟩; rcases hb with ⟨nb, hb⟩; rcases hc with ⟨nc, hc⟩
    rw [eval_isOrdPair] at hab ht
    refine ⟨((na, nb), nc), mem_hEq_t ht (mem_hOrdPair_congr
      (mem_hEq_t hab (mem_hOrdPair_congr ha hb)) hc)⟩
  · rintro ⟨⟨⟨na, nb⟩, nc⟩, ht⟩
    refine mem_hEx (hNat na) ⟨by change p ∈ hMem _ (env w); rw [hw]; exact hMem_hOmega_nat p _,
      mem_hEx (hNat nb) ⟨by change p ∈ hMem _ (env w); rw [hw]; exact hMem_hOmega_nat p _,
        mem_hEx (hNat nc) ⟨by change p ∈ hMem _ (env w); rw [hw]; exact hMem_hOmega_nat p _,
          mem_hEx (hOrdPair (hNat na) (hNat nb)) ⟨?_, ?_⟩⟩⟩⟩
    · rw [eval_isOrdPair]; exact mem_hEq_r p _
    · rw [eval_isOrdPair]; exact ht

private theorem eval_ratCmp_rep_pt {p : SpaceX} {n : ℕ} {env : Fin n → HSet} {w t1 t2 : Fin n}
    {r1 r2 : RatRep} (hw : env w = hOmega) (h1 : env t1 = hRatRep r1) (h2 : env t2 = hRatRep r2)
    (cmp : ∀ {m : ℕ}, Fin m → Fin m → Formula m) (rel : ℕ → ℕ → Prop)
    (hcmp : ∀ {m : ℕ} (e : Fin m → HSet) (i j : Fin m) (a b : ℕ),
      e i = hNat a → e j = hNat b → (p ∈ eval e (cmp i j) ↔ rel a b)) :
    p ∈ eval env (ratCmp w t1 t2 cmp) ↔
      rel (r1.1.1 * (r2.2 + 1) + r2.1.2 * (r1.2 + 1))
        (r2.1.1 * (r1.2 + 1) + r1.1.2 * (r2.2 + 1)) := by
  let L := r1.1.1 * (r2.2 + 1) + r2.1.2 * (r1.2 + 1)
  let R := r2.1.1 * (r1.2 + 1) + r1.1.2 * (r2.2 + 1)
  have hExW : ∀ {m : ℕ} (e : Fin m → HSet) (s : Fin m) (φ : Formula (m + 1)),
      e s = hOmega → (p ∈ eval e (.bEx s φ) ↔ ∃ k : ℕ, p ∈ eval (consEnv (hNat k) e) φ) := by
    intro m e s φ hs
    constructor
    · intro h; rcases mem_hEx_e h with ⟨a, ha, hφ⟩
      change p ∈ hMem a (e s) at ha; rw [hs, hMem_hOmega_pt] at ha
      rcases ha with ⟨k, hk⟩; exact ⟨k, mem_eval_congr0 hk hφ⟩
    · rintro ⟨k, hk⟩
      exact mem_hEx (hNat k) ⟨by change p ∈ hMem _ (e s); rw [hs]; exact hMem_hOmega_nat p k, hk⟩
  unfold ratCmp
  rw [hExW _ _ _ (by exact hw)]; constructor
  · rintro ⟨a1, h⟩
    rw [hExW _ _ _ (by exact hw)] at h; rcases h with ⟨b1, h⟩
    rw [hExW _ _ _ (by exact hw)] at h; rcases h with ⟨c1, h⟩
    rw [hExW _ _ _ (by exact hw)] at h; rcases h with ⟨a2, h⟩
    rw [hExW _ _ _ (by exact hw)] at h; rcases h with ⟨b2, h⟩
    rw [hExW _ _ _ (by exact hw)] at h; rcases h with ⟨c2, ht1, ht2, h⟩
    rw [eval_isTriple] at ht1 ht2
    change p ∈ hEq (env t1) (hRatRep ((a1, b1), c1)) at ht1
    change p ∈ hEq (env t2) (hRatRep ((a2, b2), c2)) at ht2
    rw [h1] at ht1; rw [h2] at ht2
    have hr1 := hEq_hRatRep_pt.mp ht1
    have hr2 := hEq_hRatRep_pt.mp ht2
    rcases (hExW _ _ _ (by exact hw)).mp h with ⟨s1, h⟩
    rcases (hExW _ _ _ (by exact hw)).mp h with ⟨s2, hs1, hs2, h⟩
    rw [eval_isSucc] at hs1 hs2
    have hs1' : s1 = c1 + 1 := hEq_hNat_pt.mp hs1
    have hs2' : s2 = c2 + 1 := hEq_hNat_pt.mp hs2
    subst hs1' hs2'
    rcases (hExW _ _ _ (by exact hw)).mp h with ⟨p1, h⟩
    rcases (hExW _ _ _ (by exact hw)).mp h with ⟨p2, h⟩
    rcases (hExW _ _ _ (by exact hw)).mp h with ⟨p3, h⟩
    rcases (hExW _ _ _ (by exact hw)).mp h with ⟨p4, h⟩
    rcases (hExW _ _ _ (by exact hw)).mp h with ⟨lhs, h⟩
    rcases (hExW _ _ _ (by exact hw)).mp h with ⟨rhs, hp1, hp2, hlhs, hp3, hp4, hrhs, hc⟩
    rw [eval_isMul_hNat _ _ _ _ _ a1 (c2 + 1) p1 (by exact hw) rfl rfl rfl] at hp1
    rw [eval_isMul_hNat _ _ _ _ _ b2 (c1 + 1) p2 (by exact hw) rfl rfl rfl] at hp2
    rw [eval_isAdd_hNat _ _ _ _ _ p1 p2 lhs (by exact hw) rfl rfl rfl] at hlhs
    rw [eval_isMul_hNat _ _ _ _ _ a2 (c1 + 1) p3 (by exact hw) rfl rfl rfl] at hp3
    rw [eval_isMul_hNat _ _ _ _ _ b1 (c2 + 1) p4 (by exact hw) rfl rfl rfl] at hp4
    rw [eval_isAdd_hNat _ _ _ _ _ p3 p4 rhs (by exact hw) rfl rfl rfl] at hrhs
    have hEqOf : ∀ {u v : ℕ}, p ∈ (if u = v then (⊤ : Ω) else ⊥) → u = v := fun {u v} h => by
      by_contra hne; rw [if_neg hne] at h; exact h
    have e1 := hEqOf hp1; have e2 := hEqOf hp2; have e3 := hEqOf hlhs
    have e4 := hEqOf hp3; have e5 := hEqOf hp4; have e6 := hEqOf hrhs
    have hrel := (hcmp _ _ _ lhs rhs rfl rfl).mp hc
    subst hr1 hr2 e1 e2 e3 e4 e5 e6
    exact hrel
  · intro hrel
    refine ⟨r1.1.1, ?_⟩; rw [hExW _ _ _ (by exact hw)]
    refine ⟨r1.1.2, ?_⟩; rw [hExW _ _ _ (by exact hw)]
    refine ⟨r1.2, ?_⟩; rw [hExW _ _ _ (by exact hw)]
    refine ⟨r2.1.1, ?_⟩; rw [hExW _ _ _ (by exact hw)]
    refine ⟨r2.1.2, ?_⟩; rw [hExW _ _ _ (by exact hw)]
    refine ⟨r2.2, ?_, ?_, ?_⟩
    · rw [eval_isTriple]; change p ∈ hEq (env t1) (hRatRep r1); rw [h1]; exact mem_hEq_r p _
    · rw [eval_isTriple]; change p ∈ hEq (env t2) (hRatRep r2); rw [h2]; exact mem_hEq_r p _
    · refine (hExW _ _ _ (by exact hw)).mpr ⟨r1.2 + 1,
        (hExW _ _ _ (by exact hw)).mpr ⟨r2.2 + 1, ?_, ?_, ?_⟩⟩
      · rw [eval_isSucc]; exact mem_hEq_r p _
      · rw [eval_isSucc]; exact mem_hEq_r p _
      · refine (hExW _ _ _ (by exact hw)).mpr ⟨r1.1.1 * (r2.2 + 1),
          (hExW _ _ _ (by exact hw)).mpr ⟨r2.1.2 * (r1.2 + 1),
            (hExW _ _ _ (by exact hw)).mpr ⟨r2.1.1 * (r1.2 + 1),
              (hExW _ _ _ (by exact hw)).mpr ⟨r1.1.2 * (r2.2 + 1),
                (hExW _ _ _ (by exact hw)).mpr ⟨L,
                  (hExW _ _ _ (by exact hw)).mpr ⟨R, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩⟩⟩⟩
        · rw [eval_isMul_hNat _ _ _ _ _ _ _ _ (by exact hw) rfl rfl rfl, if_pos rfl]; trivial
        · rw [eval_isMul_hNat _ _ _ _ _ _ _ _ (by exact hw) rfl rfl rfl, if_pos rfl]; trivial
        · rw [eval_isAdd_hNat _ _ _ _ _ _ _ _ (by exact hw) rfl rfl rfl, if_pos rfl]; trivial
        · rw [eval_isMul_hNat _ _ _ _ _ _ _ _ (by exact hw) rfl rfl rfl, if_pos rfl]; trivial
        · rw [eval_isMul_hNat _ _ _ _ _ _ _ _ (by exact hw) rfl rfl rfl, if_pos rfl]; trivial
        · rw [eval_isAdd_hNat _ _ _ _ _ _ _ _ (by exact hw) rfl rfl rfl, if_pos rfl]; trivial
        · exact (hcmp _ _ _ L R rfl rfl).mpr hrel

private theorem eval_ratEq_rep_pt {p : SpaceX} {n : ℕ} {env : Fin n → HSet} {w t1 t2 : Fin n}
    {r1 r2 : RatRep} (hw : env w = hOmega) (h1 : env t1 = hRatRep r1) (h2 : env t2 = hRatRep r2) :
    p ∈ eval env (ratEq w t1 t2) ↔ toRat r1 = toRat r2 := by
  unfold ratEq
  rw [eval_ratCmp_rep_pt hw h1 h2 Formula.eq Eq
    (fun e i j a b hi hj => by change p ∈ hEq (e i) (e j) ↔ a = b; rw [hi, hj]; exact hEq_hNat_pt),
    toRat_eq_iff]

private theorem eval_ratLt_rep_pt {p : SpaceX} {n : ℕ} {env : Fin n → HSet} {w t1 t2 : Fin n}
    {r1 r2 : RatRep} (hw : env w = hOmega) (h1 : env t1 = hRatRep r1) (h2 : env t2 = hRatRep r2) :
    p ∈ eval env (ratLt w t1 t2) ↔ toRat r1 < toRat r2 := by
  unfold ratLt
  rw [eval_ratCmp_rep_pt hw h1 h2 Formula.mem LT.lt
    (fun e i j a b hi hj => by
      change p ∈ hMem (e i) (e j) ↔ a < b; rw [hi, hj]; exact hMem_hNat_pt),
    toRat_lt_iff]

private theorem eval_isRatClass {n : ℕ} (env : Fin n → HSet) (w q : Fin n) (hw : env w = hOmega) :
    eval env (isRatClass w q) = hMem (env q) hRatSet := by
  ext p
  constructor
  · intro h
    rcases mem_hEx_e h with ⟨t, htrep, hcl⟩
    rcases (eval_isRatRep_pt (by exact hw)).mp htrep with ⟨r, htr⟩
    refine hMem_hRatSet_pt.mpr ⟨toRat r, ?_⟩
    have hsub : hEq t (hRatRep r) ⊓
        eval (consEnv t env) (.all (.iff (.mem 0 q.succ.succ)
          (.and (isRatRep w.succ.succ 0) (ratEq w.succ.succ 0 1)))) ≤
        hEq (env q) (hRatClass (toRat r)) := by
      refine hExt_pt (fun s x ⟨hxtr, hxcl⟩ hsq => ?_) (fun s x ⟨hxtr, hxcl⟩ hsr => ?_)
      · rcases mem_hMP (mem_hAll hxcl s).1 hsq with ⟨hsrep, hseq⟩
        rcases (eval_isRatRep_pt (by exact hw)).mp hsrep with ⟨sr, hsr⟩
        have hst : toRat sr = toRat r :=
          (eval_ratEq_rep_pt (by exact hw) rfl rfl).mp
            (eval_congr1 _ _ hxtr (mem_eval_congr0 hsr hseq))
        exact hMem_hRatClass_pt.mpr ⟨sr, hst, hsr⟩
      · rcases hMem_hRatClass_pt.mp hsr with ⟨sr, hst, hsr'⟩
        refine mem_hMP (mem_hAll hxcl s).2 ⟨(eval_isRatRep_pt (by exact hw)).mpr ⟨sr, hsr'⟩, ?_⟩
        have h1 := (eval_ratEq_rep_pt (p := x)
          (env := consEnv (hRatRep sr) (consEnv (hRatRep r) env))
          (w := w.succ.succ) (t1 := 0) (t2 := 1) hw rfl rfl).mpr hst
        exact eval_congr1 _ _ (mem_hEq_s hxtr) (mem_eval_congr0 (mem_hEq_s hsr') h1)
    exact hsub ⟨htr, hcl⟩
  · intro h
    rcases hMem_hRatSet_pt.mp h with ⟨r, hqr⟩
    rcases toRat_surj r with ⟨tr, htr⟩
    refine mem_hEx (hRatRep tr) ⟨(eval_isRatRep_pt (env := consEnv (hRatRep tr) env)
      (w := w.succ) (t := 0) hw).mpr ⟨tr, mem_hEq_r p _⟩, ?_⟩
    have hle : hEq (env q) (hRatClass r) ≤ eval (consEnv (hRatRep tr) env)
        (.all (.iff (.mem 0 q.succ.succ)
          (.and (isRatRep w.succ.succ 0) (ratEq w.succ.succ 0 1)))) := by
      refine le_iInf fun s => hIff_pt (fun x hx hsq => ?_) (fun x hx ⟨hsrep, hseq⟩ => ?_)
      · rcases hMem_hRatClass_pt.mp (mem_hMem_r hx hsq) with ⟨sr, hsr_eq, hsr'⟩
        refine ⟨(eval_isRatRep_pt (env := consEnv s (consEnv (hRatRep tr) env))
          (w := w.succ.succ) (t := 0) hw).mpr ⟨sr, hsr'⟩, ?_⟩
        have h1 := (eval_ratEq_rep_pt (p := x)
          (env := consEnv (hRatRep sr) (consEnv (hRatRep tr) env))
          (w := w.succ.succ) (t1 := 0) (t2 := 1) hw rfl rfl).mpr (hsr_eq.trans htr.symm)
        exact mem_eval_congr0 (mem_hEq_s hsr') h1
      · rcases (eval_isRatRep_pt (env := consEnv s (consEnv (hRatRep tr) env))
          (w := w.succ.succ) (t := 0) hw).mp hsrep with ⟨sr, hsr'⟩
        have hst : toRat sr = toRat tr :=
          (eval_ratEq_rep_pt (env := consEnv (hRatRep sr) (consEnv (hRatRep tr) env))
            (w := w.succ.succ) (t1 := 0) (t2 := 1) hw rfl rfl).mp (mem_eval_congr0 hsr' hseq)
        exact mem_hMem_r (mem_hEq_s hx) (hMem_hRatClass_pt.mpr ⟨sr, hst.trans htr, hsr'⟩)
    exact hle hqr

private theorem eval_isRatSet {n : ℕ} (env : Fin n → HSet) (w Q : Fin n) (hw : env w = hOmega) :
    eval env (isRatSet w Q) = hEq (env Q) hRatSet := by
  apply le_antisymm
  · refine hExt_pt (fun q p hp hqQ => ?_) (fun q p hp hqR => ?_)
    · have := mem_hMP (mem_hAll hp q).1 hqQ
      rwa [eval_isRatClass (consEnv q env) w.succ 0 hw] at this
    · refine mem_hMP (mem_hAll hp q).2 ?_; rwa [eval_isRatClass (consEnv q env) w.succ 0 hw]
  · refine le_iInf fun q => hIff_pt (fun p hp hqQ => ?_) (fun p hp hqR => ?_)
    · rw [eval_isRatClass (consEnv q env) w.succ 0 hw]; exact mem_hMem_r hp hqQ
    · rw [eval_isRatClass (consEnv q env) w.succ 0 hw] at hqR; exact mem_hMem_r (mem_hEq_s hp) hqR

private theorem eval_ratClassLt_pt {p : SpaceX} {n : ℕ} {env : Fin n → HSet} {w q1 q2 : Fin n}
    {r1 r2 : ℚ} (hw : env w = hOmega) (h1 : env q1 = hRatClass r1) (h2 : env q2 = hRatClass r2) :
    p ∈ eval env (ratClassLt w q1 q2) ↔ r1 < r2 := by
  constructor
  · intro h
    rcases mem_hEx_e h with ⟨t1, ht1, h⟩
    rcases mem_hEx_e h with ⟨t2, ht2, hlt⟩
    change p ∈ hMem t1 (env q1) at ht1; rw [h1] at ht1
    change p ∈ hMem t2 (env q2) at ht2; rw [h2] at ht2
    rcases hMem_hRatClass_pt.mp ht1 with ⟨s1, hs1, he1⟩
    rcases hMem_hRatClass_pt.mp ht2 with ⟨s2, hs2, he2⟩
    have := (eval_ratLt_rep_pt (r1 := s1) (r2 := s2) (by exact hw) rfl rfl).mp
      (eval_congr1 _ _ he1 (mem_eval_congr0 he2 hlt))
    rwa [hs1, hs2] at this
  · intro hlt
    rcases toRat_surj r1 with ⟨s1, hs1⟩
    rcases toRat_surj r2 with ⟨s2, hs2⟩
    refine mem_hEx (hRatRep s1)
      ⟨by change p ∈ hMem _ (env q1); rw [h1]; exact hMem_hRatClass_rep_pt.mpr hs1,
        mem_hEx (hRatRep s2)
          ⟨by change p ∈ hMem _ (env q2); rw [h2]; exact hMem_hRatClass_rep_pt.mpr hs2, ?_⟩⟩
    exact (eval_ratLt_rep_pt (r1 := s1) (r2 := s2) (by exact hw) rfl rfl).mpr (by rwa [hs1, hs2])

private theorem eval_isRatZero {n : ℕ} (env : Fin n → HSet) (w q0 : Fin n) (hw : env w = hOmega) :
    eval env (isRatZero w q0) = hEq (env q0) (hRatClass 0) := by
  ext p
  constructor
  · rintro ⟨hcl, hex⟩
    rw [eval_isRatClass _ _ _ (by exact hw)] at hcl
    rcases hMem_hRatSet_pt.mp hcl with ⟨q, hqq⟩
    rcases mem_hEx_e hex with ⟨z, hz, ht⟩
    rw [eval_isEmpty] at hz
    rcases mem_hEx_e ht with ⟨t, htr, htq⟩
    rw [eval_isTriple] at htr
    have ht0 : p ∈ hEq t (hRatRep ((0, 0), 0)) :=
      mem_hEq_t htr (mem_hOrdPair_congr (mem_hOrdPair_congr hz hz) hz)
    have h0q : toRat ((0, 0), 0) = q :=
      hMem_hRatClass_rep_pt.mp (mem_hMem_r hqq (mem_hMem_l ht0 htq))
    have h0 : toRat ((0, 0), 0) = 0 := by simp [toRat]
    rwa [h0.symm.trans h0q]
  · intro h
    refine ⟨by rw [eval_isRatClass _ _ _ (by exact hw)]; exact hMem_hRatSet_pt.mpr ⟨0, h⟩, ?_⟩
    refine mem_hEx (hNat 0) ⟨by rw [eval_isEmpty]; exact mem_hEq_r p _,
      mem_hEx (hRatRep ((0, 0), 0)) ⟨by rw [eval_isTriple]; exact mem_hEq_r p _, ?_⟩⟩
    exact mem_hMem_r (mem_hEq_s h) (hMem_hRatClass_rep_pt.mpr (by simp [toRat]))

/-! ### Section 5: Verification of `WLLPO = ⊤`, `A = ⊤`, and `B ≠ ⊤` -/

private def hRatEmbedL (q : ℚ) : HSet :=
  .mk ℚ hRatClass (fun r => if r < q then ⊤ else ⊥)

private def hRatEmbedU (q : ℚ) : HSet :=
  .mk ℚ hRatClass (fun r => if q < r then ⊤ else ⊥)

private def hRatEmbed (q : ℚ) : HSet :=
  hOrdPair (hRatEmbedL q) (hRatEmbedU q)

private theorem hMem_hRatEmbedL_pt {p : SpaceX} {x : HSet} {q : ℚ} :
    p ∈ hMem x (hRatEmbedL q) ↔ ∃ r : ℚ, r < q ∧ p ∈ hEq x (hRatClass r) := by
  unfold hRatEmbedL; rw [hMem_mk_iff]
  constructor
  · rintro ⟨r, hr, he⟩
    by_cases hlt : r < q
    · exact ⟨r, hlt, he⟩
    · rw [if_neg hlt] at hr; exact False.elim hr
  · rintro ⟨r, hlt, he⟩
    exact ⟨r, by rw [if_pos hlt]; trivial, he⟩

private theorem hMem_hRatEmbedU_pt {p : SpaceX} {x : HSet} {q : ℚ} :
    p ∈ hMem x (hRatEmbedU q) ↔ ∃ r : ℚ, q < r ∧ p ∈ hEq x (hRatClass r) := by
  unfold hRatEmbedU; rw [hMem_mk_iff]
  constructor
  · rintro ⟨r, hr, he⟩
    by_cases hlt : q < r
    · exact ⟨r, hlt, he⟩
    · rw [if_neg hlt] at hr; exact False.elim hr
  · rintro ⟨r, hlt, he⟩
    exact ⟨r, by rw [if_pos hlt]; trivial, he⟩

private theorem hMem_hRatEmbedL_q {p : SpaceX} {r q : ℚ} :
    p ∈ hMem (hRatClass r) (hRatEmbedL q) ↔ r < q := by
  rw [hMem_hRatEmbedL_pt]
  exact ⟨fun ⟨s, hs, he⟩ => (hEq_hRatClass_pt.mp he) ▸ hs, fun h => ⟨r, h, mem_hEq_r p _⟩⟩

private theorem hMem_hRatEmbedU_q {p : SpaceX} {r q : ℚ} :
    p ∈ hMem (hRatClass r) (hRatEmbedU q) ↔ q < r := by
  rw [hMem_hRatEmbedU_pt]
  exact ⟨fun ⟨s, hs, he⟩ => (hEq_hRatClass_pt.mp he) ▸ hs, fun h => ⟨r, h, mem_hEq_r p _⟩⟩

private theorem eval_isRatEmbed {n : ℕ} (env : Fin n → HSet) (w Q q x : Fin n) (r : ℚ)
    (hw : env w = hOmega) (hQ : env Q = hRatSet) (hq : env q = hRatClass r) :
    eval env (isRatEmbed w Q q x) = hEq (env x) (hRatEmbed r) := by
  ext p
  constructor
  · intro h
    rcases mem_hEx_e h with ⟨l, h⟩
    rcases mem_hEx_e h with ⟨u, hpair, hsubL, hsubU, hiffL, hiffU⟩
    rw [eval_isOrdPair] at hpair
    let C : Ω := eval (consEnv u (consEnv l env)) (isSub 1 Q.succ.succ) ⊓
      (eval (consEnv u (consEnv l env)) (isSub 0 Q.succ.succ) ⊓
        (eval (consEnv u (consEnv l env))
            (.bAll Q.succ.succ (.iff (.mem 0 2) (ratClassLt w.succ.succ.succ 0 q.succ.succ.succ))) ⊓
          eval (consEnv u (consEnv l env))
            (.bAll Q.succ.succ (.iff (.mem 0 1) (ratClassLt w.succ.succ.succ q.succ.succ.succ 0)))))
    have hCl : C ≤ hEq l (hRatEmbedL r) := by
      refine hExt_pt (fun z y hy hzl => ?_) (fun z y hy hzr => ?_)
      · have hzQ : y ∈ hMem z hRatSet := hQ ▸ mem_hMP (mem_hAll hy.1 z) hzl
        rcases hMem_hRatSet_pt.mp hzQ with ⟨s, hzs⟩
        have hs := mem_hMP (mem_hAll hy.2.2.1 (hRatClass s))
          (by change y ∈ hMem _ (env Q); rw [hQ]; exact hMem_hRatSet_q y s)
        have hlt := mem_hMP hs.1 (mem_hMem_l hzs hzl)
        exact hMem_hRatEmbedL_pt.mpr
          ⟨s, (eval_ratClassLt_pt (by exact hw) rfl (by exact hq)).mp hlt, hzs⟩
      · rcases hMem_hRatEmbedL_pt.mp hzr with ⟨s, hsr, hzs⟩
        have hs := mem_hMP (mem_hAll hy.2.2.1 (hRatClass s))
          (by change y ∈ hMem _ (env Q); rw [hQ]; exact hMem_hRatSet_q y s)
        have hml := mem_hMP hs.2 ((eval_ratClassLt_pt (by exact hw) rfl (by exact hq)).mpr hsr)
        exact mem_hMem_l (mem_hEq_s hzs) hml
    have hCu : C ≤ hEq u (hRatEmbedU r) := by
      refine hExt_pt (fun z y hy hzu => ?_) (fun z y hy hzr => ?_)
      · have hzQ : y ∈ hMem z hRatSet := hQ ▸ mem_hMP (mem_hAll hy.2.1 z) hzu
        rcases hMem_hRatSet_pt.mp hzQ with ⟨s, hzs⟩
        have hs := mem_hMP (mem_hAll hy.2.2.2 (hRatClass s))
          (by change y ∈ hMem _ (env Q); rw [hQ]; exact hMem_hRatSet_q y s)
        have hlt := mem_hMP hs.1 (mem_hMem_l hzs hzu)
        exact hMem_hRatEmbedU_pt.mpr
          ⟨s, (eval_ratClassLt_pt (by exact hw) (by exact hq) rfl).mp hlt, hzs⟩
      · rcases hMem_hRatEmbedU_pt.mp hzr with ⟨s, hrs, hzs⟩
        have hs := mem_hMP (mem_hAll hy.2.2.2 (hRatClass s))
          (by change y ∈ hMem _ (env Q); rw [hQ]; exact hMem_hRatSet_q y s)
        have hmu := mem_hMP hs.2 ((eval_ratClassLt_pt (by exact hw) (by exact hq) rfl).mpr hrs)
        exact mem_hMem_l (mem_hEq_s hzs) hmu
    exact mem_hEq_t hpair (mem_hOrdPair_congr (hCl ⟨hsubL, hsubU, hiffL, hiffU⟩)
      (hCu ⟨hsubL, hsubU, hiffL, hiffU⟩))
  · intro hx
    refine mem_hEx (hRatEmbedL r) (mem_hEx (hRatEmbedU r) ⟨?_, ?_, ?_, ?_, ?_⟩)
    · rw [eval_isOrdPair]; exact hx
    · exact (show (⊤ : Ω) ≤ _ from le_iInf fun z => le_himp_iff.mpr fun y ⟨_, hz⟩ => by
        change y ∈ hMem z (env Q); rw [hQ]
        rcases hMem_hRatEmbedL_pt.mp hz with ⟨s, _, hzs⟩
        exact hMem_hRatSet_pt.mpr ⟨s, hzs⟩) trivial
    · exact (show (⊤ : Ω) ≤ _ from le_iInf fun z => le_himp_iff.mpr fun y ⟨_, hz⟩ => by
        change y ∈ hMem z (env Q); rw [hQ]
        rcases hMem_hRatEmbedU_pt.mp hz with ⟨s, _, hzs⟩
        exact hMem_hRatSet_pt.mpr ⟨s, hzs⟩) trivial
    · exact (show (⊤ : Ω) ≤ _ from le_iInf fun z => le_himp_iff.mpr fun y ⟨_, hz⟩ => by
        change y ∈ hMem z (env Q) at hz; rw [hQ] at hz
        rcases hMem_hRatSet_pt.mp hz with ⟨s, hzs⟩
        have hle : hEq z (hRatClass s) ≤ eval (consEnv z (consEnv (hRatEmbedU r)
            (consEnv (hRatEmbedL r) env)))
            (.iff (.mem 0 2) (ratClassLt w.succ.succ.succ 0 q.succ.succ.succ)) :=
          hIff_pt
            (fun t ht hm => mem_eval_congr0 (mem_hEq_s ht)
              ((eval_ratClassLt_pt (by exact hw) rfl (by exact hq)).mpr
                (hMem_hRatEmbedL_q.mp (mem_hMem_l ht hm))))
            (fun t ht hlt => mem_hMem_l (mem_hEq_s ht)
              (hMem_hRatEmbedL_q.mpr ((eval_ratClassLt_pt (by exact hw) rfl (by exact hq)).mp
                (mem_eval_congr0 ht hlt))))
        exact hle hzs) trivial
    · exact (show (⊤ : Ω) ≤ _ from le_iInf fun z => le_himp_iff.mpr fun y ⟨_, hz⟩ => by
        change y ∈ hMem z (env Q) at hz; rw [hQ] at hz
        rcases hMem_hRatSet_pt.mp hz with ⟨s, hzs⟩
        have hle : hEq z (hRatClass s) ≤ eval (consEnv z (consEnv (hRatEmbedU r)
            (consEnv (hRatEmbedL r) env)))
            (.iff (.mem 0 1) (ratClassLt w.succ.succ.succ q.succ.succ.succ 0)) :=
          hIff_pt
            (fun t ht hm => mem_eval_congr0 (mem_hEq_s ht)
              ((eval_ratClassLt_pt (by exact hw) (by exact hq) rfl).mpr
                (hMem_hRatEmbedU_q.mp (mem_hMem_l ht hm))))
            (fun t ht hlt => mem_hMem_l (mem_hEq_s ht)
              (hMem_hRatEmbedU_q.mpr ((eval_ratClassLt_pt (by exact hw) (by exact hq) rfl).mp
                (mem_eval_congr0 ht hlt))))
        exact hle hzs) trivial

private theorem eval_forall_eq {n : ℕ} {env : Fin n → HSet} {φ ψ : Formula (n + 1)} {c : HSet}
    (hφ : ∀ a : HSet, eval (consEnv a env) φ = hEq a c)
    (hψ : eval (consEnv c env) ψ = ⊤) :
    eval env (.all (.imp φ ψ)) = ⊤ := by
  apply top_unique
  refine le_iInf fun a => le_himp_iff.mpr fun p ⟨_, ha⟩ => ?_
  rw [hφ a] at ha
  exact mem_eval_congr0 (mem_hEq_s ha) (by rw [hψ]; trivial)

private theorem eval_wllpo : eval Fin.elim0 wllpoSentence = ⊤ := by
  unfold wllpoSentence
  refine eval_forall_eq (c := hOmega) (fun a => eval_isOmega _ 0) ?_
  refine eval_forall_eq (c := hPair (hNat 0) (hNat 1)) (fun a => eval_isTwo _ 0) ?_
  refine eval_forall_eq (c := hNat 0) (fun a => eval_isEmpty _ 0) ?_
  refine eval_forall_eq (c := hNat 1) (fun a => eval_isOne _ 0) ?_
  apply top_unique
  refine le_iInf fun α => le_himp_iff.mpr (le_himp_iff.mpr (le_himp_iff.mpr ?_))
  let env5 : Fin 5 → HSet :=
    consEnv α (consEnv (hNat 1) (consEnv (hNat 0)
      (consEnv (hPair (hNat 0) (hNat 1)) (consEnv hOmega Fin.elim0))))
  let A : ℕ → Ω := fun n => hMem (hOrdPair (hNat n) (hNat 0)) α
  let B : ℕ → Ω := fun n => hMem (hOrdPair (hNat n) (hNat 1)) α
  refine hPoint fun p hp => ?_
  rcases local_connected_nhd hp with ⟨W, hpW, hWu, hconn⟩
  refine ⟨W, hpW, fun q ⟨hqW, _⟩ => ?_⟩
  have hW_fn : ∀ r ∈ W, r ∈ eval env5 (isFunc 0 4 3) := fun r hr => (hWu hr).1.1.2
  have hW_amo : ∀ r ∈ W, r ∈ eval env5 (.bAll 4 (.bAll 5 (
      .imp (isInOrdPair 2 1 3) (.imp (isInOrdPair 2 0 3) (.eq 1 0))))) :=
    fun r hr => (hWu hr).1.2
  have hcov : ∀ n : ℕ, W ≤ A n ⊔ B n := by
    intro n r hr
    rcases mem_hEx_e (mem_hMP (mem_hAll (hW_fn r hr).2.1 (hNat n)) (hMem_hOmega_nat r n)) with
      ⟨v, hv, hmv⟩
    rw [eval_isInOrdPair] at hmv
    change r ∈ hMem v (hPair (hNat 0) (hNat 1)) at hv
    rw [hMem_hPair] at hv
    rcases hv with h0 | h1
    · exact Or.inl (mem_hMem_l (mem_hOrdPair_congr (mem_hEq_r r _) h0) hmv)
    · exact Or.inr (mem_hMem_l (mem_hOrdPair_congr (mem_hEq_r r _) h1) hmv)
  have hdisj : ∀ n : ℕ, W ⊓ A n ⊓ B n ≤ ⊥ := by
    intro n r ⟨⟨hrW, hA⟩, hB⟩
    have h01 := mem_hFunc_unique (f := 0) (a := 4) (b := 3) (hW_fn r hrW)
      (hMem_hOmega_nat r n)
      (by change r ∈ hMem (hNat 0) (hPair (hNat 0) (hNat 1))
          rw [hMem_hPair]; exact Or.inl (mem_hEq_r r _))
      (by change r ∈ hMem (hNat 1) (hPair (hNat 0) (hNat 1))
          rw [hMem_hPair]; exact Or.inr (mem_hEq_r r _))
      hA hB
    exact absurd (hEq_hNat_pt.mp h01) (by omega)
  have hsplit : ∀ n : ℕ, W ≤ A n ∨ W ≤ B n := fun n => hconn (A n) (B n) (hcov n) (hdisj n)
  by_cases heven : ∀ n : ℕ, W ≤ A (n + n)
  · left
    have hle : W ≤ eval env5 (.bAll 4 (.bAll 5 (.imp (isAdd 6 1 1 0) (isInOrdPair 2 0 4)))) := by
      refine le_iInf fun n => le_himp_iff.mpr (le_iInf fun d => le_himp_iff.mpr
        (le_himp_iff.mpr fun r ⟨⟨⟨hrW, hn⟩, hd⟩, hadd⟩ => ?_))
      rcases hMem_hOmega_pt.mp hn with ⟨kn, hkn⟩
      rcases hMem_hOmega_pt.mp hd with ⟨kd, hkd⟩
      have hadd' : r ∈ eval (consEnv (hNat kd) (consEnv (hNat kn) env5)) (isAdd 6 1 1 0) :=
        eval_congr1 _ _ hkn (mem_eval_congr0 hkd hadd)
      rw [eval_isAdd_hNat _ _ _ _ _ kn kn kd rfl rfl rfl rfl] at hadd'
      by_cases he : kn + kn = kd
      · rw [eval_isInOrdPair]
        exact mem_hMem_l (mem_hOrdPair_congr (mem_hEq_s (he ▸ hkd)) (mem_hEq_r r _)) (heven kn hrW)
      · rw [if_neg he] at hadd'; exact False.elim hadd'
    exact hle hqW
  · right
    have hex : ∃ n : ℕ, ¬ (W ≤ A (n + n)) :=
      Classical.byContradiction fun h => heven fun n =>
        Classical.byContradiction fun hn => h ⟨n, hn⟩
    rcases hex with ⟨n0, hn0⟩
    have hBn0 : W ≤ B (n0 + n0) := (hsplit (n0 + n0)).resolve_left hn0
    have hodd : ∀ m : ℕ, W ≤ A (m + m + 1) := fun m => by
      rcases hsplit (m + m + 1) with hA | hBm
      · exact hA
      · intro r hrW
        have h1 := mem_hMP (mem_hAll (hW_amo r hrW) (hNat (n0 + n0))) (hMem_hOmega_nat r _)
        have h2 := mem_hMP (mem_hAll h1 (hNat (m + m + 1))) (hMem_hOmega_nat r _)
        have h3 := mem_hMP (mem_hMP h2 (by rw [eval_isInOrdPair]; exact hBn0 hrW))
          (by rw [eval_isInOrdPair]; exact hBm hrW)
        exact absurd (hEq_hNat_pt.mp h3) (by omega)
    have hle : W ≤ eval env5 (.bAll 4 (.bAll 5 (.imp (isAdd 6 1 1 0)
        (.bAll 6 (.imp (isSucc 0 1) (isInOrdPair 3 0 5)))))) := by
      refine le_iInf fun m => le_himp_iff.mpr (le_iInf fun d => le_himp_iff.mpr
        (le_himp_iff.mpr (le_iInf fun sd => le_himp_iff.mpr
          (le_himp_iff.mpr fun r ⟨⟨⟨⟨⟨hrW, hm⟩, hd⟩, hadd⟩, hsd⟩, hsucc⟩ => ?_))))
      rcases hMem_hOmega_pt.mp hm with ⟨km, hkm⟩
      rcases hMem_hOmega_pt.mp hd with ⟨kd, hkd⟩
      rcases hMem_hOmega_pt.mp hsd with ⟨ksd, hksd⟩
      have hadd' : r ∈ eval (consEnv (hNat kd) (consEnv (hNat km) env5)) (isAdd 6 1 1 0) :=
        eval_congr1 _ _ hkm (mem_eval_congr0 hkd hadd)
      rw [eval_isAdd_hNat _ _ _ _ _ km km kd rfl rfl rfl rfl] at hadd'
      by_cases he : km + km = kd
      · rw [eval_isSucc] at hsucc
        have hs : ksd = kd + 1 :=
          hEq_hNat_pt.mp (mem_hEq_t (mem_hEq_s hksd) (mem_hEq_t hsucc (mem_hSucc_congr hkd)))
        rw [eval_isInOrdPair]
        exact mem_hMem_l (mem_hOrdPair_congr (mem_hEq_s ((hs.trans (congrArg (· + 1) he.symm)) ▸
          hksd)) (mem_hEq_r r _)) (hodd km hrW)
      · rw [if_neg he] at hadd'; exact False.elim hadd'
    exact hle hqW

private theorem const_of_cont_Ioo_irr {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioo a b))
    (hirr : ∀ r ∈ Set.Ioo a b, ∀ q : ℚ, f r ≠ (q : ℝ))
    {x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) : f x = f y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases exists_rat_btwn hlt with ⟨q, hq1, hq2⟩
    rcases le_or_gt x y with hxy | hyx
    · have hsub : Set.Icc x y ⊆ Set.Ioo a b := fun z hz =>
        ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩
      rcases intermediate_value_Icc hxy (hf.mono hsub) ⟨hq1.le, hq2.le⟩ with ⟨z, hz, hzq⟩
      exact hirr z (hsub hz) q hzq
    · have hsub : Set.Icc y x ⊆ Set.Ioo a b := fun z hz =>
        ⟨lt_of_lt_of_le hy.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩
      rcases intermediate_value_Icc' hyx.le (hf.mono hsub) ⟨hq1.le, hq2.le⟩ with ⟨z, hz, hzq⟩
      exact hirr z (hsub hz) q hzq
  · rcases exists_rat_btwn hgt with ⟨q, hq1, hq2⟩
    rcases le_or_gt y x with hyx | hxy
    · have hsub : Set.Icc y x ⊆ Set.Ioo a b := fun z hz =>
        ⟨lt_of_lt_of_le hy.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩
      rcases intermediate_value_Icc hyx (hf.mono hsub) ⟨hq1.le, hq2.le⟩ with ⟨z, hz, hzq⟩
      exact hirr z (hsub hz) q hzq
    · have hsub : Set.Icc x y ⊆ Set.Ioo a b := fun z hz =>
        ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩
      rcases intermediate_value_Icc' hxy.le (hf.mono hsub) ⟨hq1.le, hq2.le⟩ with ⟨z, hz, hzq⟩
      exact hirr z (hsub hz) q hzq

private theorem eval_a_const_sign (x l u : HSet) (W V : Ω) (g : SpaceX → ℝ) (c : ℝ)
    (env5 : Fin 5 → HSet)
    (henv : env5 = consEnv x (consEnv (hRatEmbed 0) (consEnv (hRatClass 0)
      (consEnv hRatSet (consEnv hOmega Fin.elim0)))))
    (hW_eq : ∀ z ∈ W, z ∈ hEq x (hOrdPair l u))
    (hg_lt : ∀ z ∈ W, ∀ q : ℚ, (q : ℝ) < g z ↔ z ∈ W ∧ z ∈ hMem (hRatClass q) l)
    (hgt_lt : ∀ z ∈ W, ∀ q : ℚ, g z < (q : ℝ) ↔ z ∈ W ∧ z ∈ hMem (hRatClass q) u)
    (hVW : V ≤ W) (hgc : ∀ z ∈ V, g z = c) {p : SpaceX} (hpV : p ∈ V) :
    p ∈ eval env5 (.or (realLe 3 0 1) (realLe 3 1 0)) := by
  subst henv
  rcases le_or_gt c 0 with hc | hc
  · left
    have hle : V ≤ eval (consEnv x (consEnv (hRatEmbed 0) (consEnv (hRatClass 0)
        (consEnv hRatSet (consEnv hOmega Fin.elim0))))) (realLe 3 0 1) :=
      le_himp_iff.mpr fun z ⟨hzV, hlt⟩ => by
        rcases mem_hEx_e hlt with ⟨l1, h⟩; rcases mem_hEx_e h with ⟨u1, h⟩
        rcases mem_hEx_e h with ⟨l2, h⟩; rcases mem_hEx_e h with ⟨u2, hp1, hp2, hqex⟩
        rw [eval_isOrdPair] at hp1 hp2
        rcases mem_hEx_e hqex with ⟨a, ha, hau, hal⟩
        rcases hMem_hRatSet_pt.mp ha with ⟨q, hq⟩
        have hu1 := (mem_hOrdPair_inj (mem_hEq_s hp1)).2
        have hl2 := (mem_hOrdPair_inj (mem_hEq_t (mem_hEq_s hp2) (hW_eq z (hVW hzV)))).1
        have hq0 : (0 : ℚ) < q := hMem_hRatEmbedU_q.mp (mem_hMem_r hu1 (mem_hMem_l hq hau))
        have hqL : z ∈ W ∧ z ∈ hMem (hRatClass q) l :=
          ⟨hVW hzV, mem_hMem_r hl2 (mem_hMem_l hq hal)⟩
        have hqg : (q : ℝ) < c := hgc z hzV ▸ (hg_lt z (hVW hzV) q).mpr hqL
        have hq0r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
        linarith
    exact hle hpV
  · right
    have hle : V ≤ eval (consEnv x (consEnv (hRatEmbed 0) (consEnv (hRatClass 0)
        (consEnv hRatSet (consEnv hOmega Fin.elim0))))) (realLe 3 1 0) :=
      le_himp_iff.mpr fun z ⟨hzV, hlt⟩ => by
        rcases mem_hEx_e hlt with ⟨l1, h⟩; rcases mem_hEx_e h with ⟨u1, h⟩
        rcases mem_hEx_e h with ⟨l2, h⟩; rcases mem_hEx_e h with ⟨u2, hp1, hp2, hqex⟩
        rw [eval_isOrdPair] at hp1 hp2
        rcases mem_hEx_e hqex with ⟨a, ha, hau, hal⟩
        rcases hMem_hRatSet_pt.mp ha with ⟨q, hq⟩
        have hu1 := (mem_hOrdPair_inj (mem_hEq_t (mem_hEq_s hp1) (hW_eq z (hVW hzV)))).2
        have hl2 := (mem_hOrdPair_inj (mem_hEq_s hp2)).1
        have hq0 : q < 0 := hMem_hRatEmbedL_q.mp (mem_hMem_r hl2 (mem_hMem_l hq hal))
        have hqU : z ∈ W ∧ z ∈ hMem (hRatClass q) u :=
          ⟨hVW hzV, mem_hMem_r hu1 (mem_hMem_l hq hau)⟩
        have hgq : c < (q : ℝ) := hgc z hzV ▸ (hgt_lt z (hVW hzV) q).mpr hqU
        have hq0r : (q : ℝ) < 0 := by exact_mod_cast hq0
        linarith
    exact hle hpV

private theorem spaceX_loc_const_of_irr {W : Ω} {g : SpaceX → ℝ}
    (hT_irr : ∀ (r : ℝ) (hr : r ≠ 0), ptT r hr ∈ W → ∀ q : ℚ, g (ptT r hr) ≠ (q : ℝ))
    (hFT_eq : ∀ (r : ℝ) (hr : r ≠ 0), ptF r ∈ W → g (ptF r) = g (ptT r hr))
    (hcont : ContinuousOn (fun r => g (ptF r)) (baseSlice W))
    {p : SpaceX} (hpW : p ∈ W) :
    ∃ V : Ω, ∃ c : ℝ, p ∈ V ∧ V ≤ W ∧ ∀ z ∈ V, g z = c := by
  rcases spaceX_cases p with ⟨r0, rfl⟩ | ⟨r0, hr0, rfl⟩
  · rcases open_mem_band hpW with ⟨ε, hε, hband⟩
    by_cases hr0 : r0 = 0
    · subst hr0
      let V := bandOpen (-ε) ε
      have hVW : V ≤ W := fun z hz => hband (by simpa only [zero_sub, zero_add] using hz)
      have hsp : Set.Ioo 0 ε ⊆ baseSlice W := fun s hs =>
        hVW (ptF_mem_band ⟨lt_trans (neg_lt_zero.mpr hε) hs.1, hs.2⟩)
      have hsn : Set.Ioo (-ε) 0 ⊆ baseSlice W := fun s hs =>
        hVW (ptF_mem_band ⟨hs.1, lt_trans hs.2 hε⟩)
      let c := g (ptF (ε / 2))
      have hpos : ∀ s ∈ Set.Ioo 0 ε, g (ptF s) = c := fun s hs =>
        const_of_cont_Ioo_irr (hcont.mono hsp)
          (fun t ht q => by
            rw [hFT_eq t ht.1.ne' (hsp ht)]
            exact hT_irr t ht.1.ne' (ptT_mem_of_ptF ht.1.ne' (hsp ht)) q)
          hs ⟨by linarith, by linarith⟩
      have hneg : ∀ s ∈ Set.Ioo (-ε) 0, g (ptF s) = g (ptF (-ε / 2)) := fun s hs =>
        const_of_cont_Ioo_irr (hcont.mono hsn)
          (fun t ht q => by
            rw [hFT_eq t ht.2.ne (hsn ht)]
            exact hT_irr t ht.2.ne (ptT_mem_of_ptF ht.2.ne (hsn ht)) q)
          hs ⟨by linarith, by linarith⟩
      have h0p : g (ptF 0) = c := by
        by_contra hne
        have hd : 0 < |g (ptF 0) - c| := abs_pos.mpr (sub_ne_zero.mpr hne)
        rcases Metric.continuousOn_iff.mp hcont 0 hpW _ hd with ⟨δ, hδ, hdel⟩
        let s := min (δ / 2) (ε / 2)
        have hs0 : 0 < s := lt_min (by linarith) (by linarith)
        have hsε : s < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hsd : dist s 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hgs := hdel s (hsp ⟨hs0, hsε⟩) hsd
        rw [hpos s ⟨hs0, hsε⟩, Real.dist_eq, abs_sub_comm] at hgs
        exact lt_irrefl _ hgs
      have h0n : g (ptF 0) = g (ptF (-ε / 2)) := by
        by_contra hne
        have hd : 0 < |g (ptF 0) - g (ptF (-ε / 2))| := abs_pos.mpr (sub_ne_zero.mpr hne)
        rcases Metric.continuousOn_iff.mp hcont 0 hpW _ hd with ⟨δ, hδ, hdel⟩
        let s := -min (δ / 2) (ε / 2)
        have hs0 : s < 0 := neg_lt_zero.mpr (lt_min (by linarith) (by linarith))
        have hsε : -ε < s := neg_lt_neg (lt_of_le_of_lt (min_le_right _ _) (by linarith))
        have hsd : dist s 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_neg hs0, neg_neg]
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hgs := hdel s (hsn ⟨hsε, hs0⟩) hsd
        rw [hneg s ⟨hsε, hs0⟩, Real.dist_eq, abs_sub_comm] at hgs
        exact lt_irrefl _ hgs
      refine ⟨V, c, ptF_mem_band ⟨by linarith, hε⟩, hVW, fun z hz => ?_⟩
      have hzF : g (ptF z.val.1) = c := by
        rcases lt_trichotomy z.val.1 0 with hlt | heq | hgt
        · rw [hneg z.val.1 ⟨hz.1, hlt⟩, ← h0n, h0p]
        · rw [heq, h0p]
        · exact hpos z.val.1 ⟨hgt, hz.2⟩
      rcases spaceX_cases z with ⟨s, rfl⟩ | ⟨s, hs, rfl⟩
      · exact hzF
      · rw [← hFT_eq s hs (hVW (ptF_mem_band hz))]; exact hzF
    · let δ := min ε (|r0| / 2)
      have hδ : 0 < δ := lt_min hε (by positivity)
      let V := bandOpen (r0 - δ) (r0 + δ)
      have hVW : V ≤ W := fun z hz =>
        hband ⟨by linarith [min_le_left ε (|r0| / 2), hz.1],
          by linarith [min_le_left ε (|r0| / 2), hz.2]⟩
      have hne0 : ∀ s ∈ Set.Ioo (r0 - δ) (r0 + δ), s ≠ 0 := fun s hs h0 => by
        subst h0
        have h1 : |r0| < δ := abs_lt.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have h2 : δ ≤ |r0| / 2 := min_le_right _ _
        have h3 : 0 < |r0| := abs_pos.mpr hr0
        linarith
      have hsub : Set.Ioo (r0 - δ) (r0 + δ) ⊆ baseSlice W := fun s hs => hVW (ptF_mem_band hs)
      refine ⟨V, g (ptF r0), ptF_mem_band ⟨by linarith, by linarith⟩, hVW, fun z hz => ?_⟩
      have hzF : g (ptF z.val.1) = g (ptF r0) :=
        const_of_cont_Ioo_irr (hcont.mono hsub)
          (fun t ht q => by
            rw [hFT_eq t (hne0 t ht) (hsub ht)]
            exact hT_irr t (hne0 t ht) (ptT_mem_of_ptF (hne0 t ht) (hsub ht)) q)
          hz ⟨by linarith, by linarith⟩
      rcases spaceX_cases z with ⟨s, rfl⟩ | ⟨s, hs, rfl⟩
      · exact hzF
      · rw [← hFT_eq s hs (hVW (ptF_mem_band hz))]; exact hzF
  · exact ⟨singletonT r0 hr0, g (ptT r0 hr0), mem_singletonT hr0,
      fun z hz => eq_of_mem_singletonT hz ▸ hpW, fun z hz => by rw [eq_of_mem_singletonT hz]⟩

private theorem eval_a_from_cut (x l u : HSet) (W : Ω)
    (env5 : Fin 5 → HSet)
    (henv : env5 = consEnv x (consEnv (hRatEmbed 0) (consEnv (hRatClass 0)
      (consEnv hRatSet (consEnv hOmega Fin.elim0)))))
    (hW_eq : ∀ z ∈ W, z ∈ hEq x (hOrdPair l u))
    (hW_notQ : ∀ z ∈ W, ∀ q : ℚ, z ∈ hEq x (hRatEmbed q) → False)
    (hsubL : ∀ z ∈ W, ∀ a, z ∈ hMem a l → z ∈ hMem a hRatSet)
    (hsubU : ∀ z ∈ W, ∀ a, z ∈ hMem a u → z ∈ hMem a hRatSet)
    (hinhL : ∀ z ∈ W, ∃ q : ℚ, z ∈ hMem (hRatClass q) l)
    (hinhU : ∀ z ∈ W, ∃ q : ℚ, z ∈ hMem (hRatClass q) u)
    (hrndL : ∀ z ∈ W, ∀ q : ℚ, z ∈ hMem (hRatClass q) l ↔
      ∃ r : ℚ, q < r ∧ z ∈ hMem (hRatClass r) l)
    (hrndU : ∀ z ∈ W, ∀ q : ℚ, z ∈ hMem (hRatClass q) u ↔
      ∃ r : ℚ, r < q ∧ z ∈ hMem (hRatClass r) u)
    (hdisjLU : ∀ z ∈ W, ∀ q : ℚ, z ∈ hMem (hRatClass q) l → z ∈ hMem (hRatClass q) u → False)
    (hloc : ∀ z ∈ W, ∀ q1 q2 : ℚ, q1 < q2 →
      z ∈ hMem (hRatClass q1) l ∨ z ∈ hMem (hRatClass q2) u)
    {p : SpaceX} (hpW : p ∈ W) :
    p ∈ eval env5 (.or (realLe 3 0 1) (realLe 3 1 0)) := by
  have hlt_of_LU : ∀ z ∈ W, ∀ q1 q2 : ℚ,
      z ∈ hMem (hRatClass q1) l → z ∈ hMem (hRatClass q2) u → q1 < q2 := by
    intro z hz q1 q2 h1 h2
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
    · exact hdisjLU z hz q1 h1 (heq ▸ h2)
    · exact hdisjLU z hz q2 ((hrndL z hz q2).mpr ⟨q1, hgt, h1⟩) h2
  let g : SpaceX → ℝ := fun z =>
    sSup ((fun q : ℚ => (q : ℝ)) '' {q : ℚ | z ∈ W ∧ z ∈ hMem (hRatClass q) l})
  have hg_lt : ∀ z ∈ W, ∀ q : ℚ, (q : ℝ) < g z ↔ z ∈ W ∧ z ∈ hMem (hRatClass q) l := by
    intro z hz q
    have hne : ((fun r : ℚ => (r : ℝ)) '' {r : ℚ | z ∈ W ∧ z ∈ hMem (hRatClass r) l}).Nonempty :=
      let ⟨r, hr⟩ := hinhL z hz; ⟨r, r, ⟨hz, hr⟩, rfl⟩
    have hbdd : BddAbove ((fun r : ℚ => (r : ℝ)) ''
        {r : ℚ | z ∈ W ∧ z ∈ hMem (hRatClass r) l}) :=
      let ⟨s, hs⟩ := hinhU z hz
      ⟨s, fun _ ⟨r, hr, he⟩ => he ▸ Rat.cast_le.mpr (hlt_of_LU z hz r s hr.2 hs).le⟩
    constructor
    · intro hlt
      rcases (lt_csSup_iff hbdd hne).mp hlt with ⟨_, ⟨r, hr, rfl⟩, hqr⟩
      exact ⟨hz, (hrndL z hz q).mpr ⟨r, Rat.cast_lt.mp hqr, hr.2⟩⟩
    · intro hL
      rcases (hrndL z hz q).mp hL.2 with ⟨r, hqr, hr⟩
      exact lt_of_lt_of_le (Rat.cast_lt.mpr hqr) (le_csSup hbdd ⟨r, ⟨hz, hr⟩, rfl⟩)
  have hgt_lt : ∀ z ∈ W, ∀ q : ℚ, g z < (q : ℝ) ↔ z ∈ W ∧ z ∈ hMem (hRatClass q) u := by
    intro z hz q
    have hne : ((fun r : ℚ => (r : ℝ)) '' {r : ℚ | z ∈ W ∧ z ∈ hMem (hRatClass r) l}).Nonempty :=
      let ⟨r, hr⟩ := hinhL z hz; ⟨r, r, ⟨hz, hr⟩, rfl⟩
    constructor
    · intro hlt
      rcases exists_rat_btwn hlt with ⟨r, hgr, hrq⟩
      have hnotL : ¬ (z ∈ hMem (hRatClass r) l) :=
        fun hL => not_lt_of_ge ((hg_lt z hz r).mpr ⟨hz, hL⟩).le hgr
      exact ⟨hz, (hloc z hz r q (by exact_mod_cast hrq)).resolve_left hnotL⟩
    · intro hU
      rcases (hrndU z hz q).mp hU.2 with ⟨r, hrq, hr⟩
      have hle : g z ≤ (r : ℝ) :=
        csSup_le hne fun _ ⟨s, hs, he⟩ => he ▸ Rat.cast_le.mpr (hlt_of_LU z hz s r hs.2 hr).le
      exact lt_of_le_of_lt hle (by exact_mod_cast hrq)
  have hT_irr : ∀ (r : ℝ) (hr : r ≠ 0), ptT r hr ∈ W → ∀ q : ℚ, g (ptT r hr) ≠ (q : ℝ) := by
    intro r hr hW q hgq
    let S := singletonT r hr
    have hSl : S ≤ hEq l (hRatEmbedL q) := hExt_pt
      (fun z y hy hzl => by
        have hye : y = ptT r hr := eq_of_mem_singletonT hy; subst hye
        rcases hMem_hRatSet_pt.mp (hsubL _ hW z hzl) with ⟨s, hzs⟩
        have hsq : s < q := by
          have := (hg_lt _ hW s).mpr ⟨hW, mem_hMem_l hzs hzl⟩; rw [hgq] at this; exact_mod_cast this
        exact hMem_hRatEmbedL_pt.mpr ⟨s, hsq, hzs⟩)
      (fun z y hy hzr => by
        have hye : y = ptT r hr := eq_of_mem_singletonT hy; subst hye
        rcases hMem_hRatEmbedL_pt.mp hzr with ⟨s, hsq, hzs⟩
        exact mem_hMem_l (mem_hEq_s hzs) ((hg_lt _ hW s).mp (by rw [hgq]; exact_mod_cast hsq)).2)
    have hSu : S ≤ hEq u (hRatEmbedU q) := hExt_pt
      (fun z y hy hzu => by
        have hye : y = ptT r hr := eq_of_mem_singletonT hy; subst hye
        rcases hMem_hRatSet_pt.mp (hsubU _ hW z hzu) with ⟨s, hzs⟩
        have hqs : q < s := by
          have := (hgt_lt _ hW s).mpr ⟨hW, mem_hMem_l hzs hzu⟩
          rw [hgq] at this; exact_mod_cast this
        exact hMem_hRatEmbedU_pt.mpr ⟨s, hqs, hzs⟩)
      (fun z y hy hzr => by
        have hye : y = ptT r hr := eq_of_mem_singletonT hy; subst hye
        rcases hMem_hRatEmbedU_pt.mp hzr with ⟨s, hqs, hzs⟩
        exact mem_hMem_l (mem_hEq_s hzs) ((hgt_lt _ hW s).mp (by rw [hgq]; exact_mod_cast hqs)).2)
    exact hW_notQ _ hW q (mem_hEq_t (hW_eq _ hW)
      (mem_hOrdPair_congr (hSl (mem_singletonT hr)) (hSu (mem_singletonT hr))))
  have hFT_eq : ∀ (r : ℝ) (hr : r ≠ 0), ptF r ∈ W → g (ptF r) = g (ptT r hr) := by
    intro r hr hfW
    have htW : ptT r hr ∈ W := ptT_mem_of_ptF hr hfW
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases exists_rat_btwn hlt with ⟨q, h1, h2⟩
      have hU : ptT r hr ∈ W ⊓ hMem (hRatClass q) u :=
        ptT_mem_of_ptF hr ((hgt_lt _ hfW q).mp h1)
      exact not_lt_of_ge ((hgt_lt _ htW q).mpr hU).le h2
    · rcases exists_rat_btwn hgt with ⟨q, h1, h2⟩
      have hL : ptT r hr ∈ W ⊓ hMem (hRatClass q) l :=
        ptT_mem_of_ptF hr ((hg_lt _ hfW q).mp h2)
      exact not_lt_of_ge ((hg_lt _ htW q).mpr hL).le h1
  have hcont : ContinuousOn (fun r => g (ptF r)) (baseSlice W) := by
    rw [Metric.continuousOn_iff]
    intro r hr ε hε
    rcases exists_rat_btwn (sub_lt_self (g (ptF r)) hε) with ⟨q1, hq1a, hq1b⟩
    rcases exists_rat_btwn (lt_add_of_pos_right (g (ptF r)) hε) with ⟨q2, hq2a, hq2b⟩
    have hmem : ptF r ∈ (W ⊓ hMem (hRatClass q1) l) ⊓ (W ⊓ hMem (hRatClass q2) u) :=
      ⟨(hg_lt _ hr q1).mp hq1b, (hgt_lt _ hr q2).mp hq2a⟩
    rcases open_mem_band hmem with ⟨δ, hδ, hband⟩
    refine ⟨δ, hδ, fun s hs hds => ?_⟩
    rw [Real.dist_eq, abs_lt] at hds ⊢
    have hsb := ptF_mem_band (a := r - δ) (b := r + δ) (r := s) ⟨by linarith, by linarith⟩
    exact ⟨by linarith [(hg_lt _ hs q1).mpr (hband hsb).1],
      by linarith [(hgt_lt _ hs q2).mpr (hband hsb).2]⟩
  rcases spaceX_loc_const_of_irr hT_irr hFT_eq hcont hpW with ⟨V, c, hpV, hVW, hgc⟩
  exact eval_a_const_sign x l u W V g c env5 henv hW_eq hg_lt hgt_lt hVW hgc hpV

private theorem eval_a_cut (x l u : HSet) {p : SpaceX}
    (hp : p ∈ eval (consEnv x (consEnv (hRatEmbed 0) (consEnv (hRatClass 0)
        (consEnv hRatSet (consEnv hOmega Fin.elim0)))))
      (.not (.bEx 3 (isRatEmbed 5 4 0 1))) ⊓
      (hEq x (hOrdPair l u) ⊓
        eval (consEnv u (consEnv l (consEnv x (consEnv (hRatEmbed 0) (consEnv (hRatClass 0)
          (consEnv hRatSet (consEnv hOmega Fin.elim0)))))))
          (isDedekindCut 6 5 1 0))) :
    p ∈ eval (consEnv x (consEnv (hRatEmbed 0) (consEnv (hRatClass 0)
        (consEnv hRatSet (consEnv hOmega Fin.elim0)))))
      (.or (realLe 3 0 1) (realLe 3 1 0)) := by
  let env5 : Fin 5 → HSet :=
    consEnv x (consEnv (hRatEmbed 0) (consEnv (hRatClass 0)
      (consEnv hRatSet (consEnv hOmega Fin.elim0))))
  let W : Ω := eval env5 (.not (.bEx 3 (isRatEmbed 5 4 0 1))) ⊓
    (hEq x (hOrdPair l u) ⊓ eval (consEnv u (consEnv l env5)) (isDedekindCut 6 5 1 0))
  refine eval_a_from_cut x l u W env5 rfl (fun _ hz => hz.2.1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro z hz q hxq
    exact mem_hMP hz.1 (mem_hEx (hRatClass q) ⟨hMem_hRatSet_q z q, by
      rw [eval_isRatEmbed _ _ _ _ _ q rfl rfl rfl]; exact hxq⟩)
  · exact fun z hz a ha => mem_hMP (mem_hAll hz.2.2.1.1 a) ha
  · exact fun z hz a ha => mem_hMP (mem_hAll hz.2.2.1.2 a) ha
  · intro z hz
    rcases mem_hEx_e hz.2.2.2.1.1 with ⟨a, ha, hal⟩
    rcases hMem_hRatSet_pt.mp ha with ⟨q, hq⟩
    exact ⟨q, mem_hMem_l hq hal⟩
  · intro z hz
    rcases mem_hEx_e hz.2.2.2.1.2 with ⟨a, ha, hau⟩
    rcases hMem_hRatSet_pt.mp ha with ⟨q, hq⟩
    exact ⟨q, mem_hMem_l hq hau⟩
  · intro z hz q
    have hq := mem_hMP (mem_hAll hz.2.2.2.2.1 (hRatClass q)) (hMem_hRatSet_q z q)
    constructor
    · intro hL
      rcases mem_hEx_e (mem_hMP hq.1 hL) with ⟨a, ha, hlt, hal⟩
      rcases hMem_hRatSet_pt.mp ha with ⟨r, hr⟩
      exact ⟨r, (eval_ratClassLt_pt rfl rfl rfl).mp (mem_eval_congr0 hr hlt), mem_hMem_l hr hal⟩
    · rintro ⟨r, hqr, hr⟩
      exact mem_hMP hq.2 (mem_hEx (hRatClass r)
        ⟨hMem_hRatSet_q z r, (eval_ratClassLt_pt rfl rfl rfl).mpr hqr, hr⟩)
  · intro z hz q
    have hq := mem_hMP (mem_hAll hz.2.2.2.2.2.1 (hRatClass q)) (hMem_hRatSet_q z q)
    constructor
    · intro hU
      rcases mem_hEx_e (mem_hMP hq.1 hU) with ⟨a, ha, hlt, hau⟩
      rcases hMem_hRatSet_pt.mp ha with ⟨r, hr⟩
      exact ⟨r, (eval_ratClassLt_pt rfl rfl rfl).mp (mem_eval_congr0 hr hlt), mem_hMem_l hr hau⟩
    · rintro ⟨r, hrq, hr⟩
      exact mem_hMP hq.2 (mem_hEx (hRatClass r)
        ⟨hMem_hRatSet_q z r, (eval_ratClassLt_pt rfl rfl rfl).mpr hrq, hr⟩)
  · exact fun z hz q hL hU =>
      mem_hMP (mem_hMP (mem_hAll hz.2.2.2.2.2.2.1 (hRatClass q)) (hMem_hRatSet_q z q)) ⟨hL, hU⟩
  · intro z hz q1 q2 hlt
    have h1 := mem_hMP (mem_hAll hz.2.2.2.2.2.2.2 (hRatClass q1)) (hMem_hRatSet_q z q1)
    have h2 := mem_hMP (mem_hAll h1 (hRatClass q2)) (hMem_hRatSet_q z q2)
    exact mem_hMP h2 ((eval_ratClassLt_pt rfl rfl rfl).mpr hlt)

private theorem eval_a : eval Fin.elim0 aSentence = ⊤ := by
  unfold aSentence
  refine eval_forall_eq (c := hOmega) (fun _ => eval_isOmega _ 0) ?_
  refine eval_forall_eq (c := hRatSet) (fun _ => eval_isRatSet _ _ _ rfl) ?_
  refine eval_forall_eq (c := hRatClass 0) (fun _ => eval_isRatZero _ _ _ rfl) ?_
  refine eval_forall_eq (c := hRatEmbed 0) (fun _ => eval_isRatEmbed _ _ _ _ _ 0 rfl rfl rfl) ?_
  apply top_unique
  refine le_iInf fun x => le_himp_iff.mpr (le_himp_iff.mpr fun p ⟨⟨_, hreal⟩, hnotQ⟩ => ?_)
  rcases mem_hEx_e hreal with ⟨l, hrl⟩
  rcases mem_hEx_e hrl with ⟨u, hpair, hcut⟩
  rw [eval_isOrdPair] at hpair
  exact eval_a_cut x l u ⟨hnotQ, hpair, hcut⟩

/-! #### Explicit counterexample `x_id(r, b) = r` refuting `(B)` at `(0, false)` -/

private def idLOpen (q : ℚ) : Ω :=
  ⟨{p : SpaceX | (q : ℝ) < p.val.1}, ⟨isOpen_Ioi, fun _ _ h => h⟩⟩

private def idUOpen (q : ℚ) : Ω :=
  ⟨{p : SpaceX | p.val.1 < (q : ℝ)}, ⟨isOpen_Iio, fun _ _ h => h⟩⟩

private def hIdL : HSet :=
  .mk ℚ hRatClass idLOpen

private def hIdU : HSet :=
  .mk ℚ hRatClass idUOpen

private def hIdReal : HSet :=
  hOrdPair hIdL hIdU

private theorem hMem_hIdL_pt {p : SpaceX} {x : HSet} :
    p ∈ hMem x hIdL ↔ ∃ q : ℚ, (q : ℝ) < p.val.1 ∧ p ∈ hEq x (hRatClass q) := by
  unfold hIdL; exact hMem_mk_iff

private theorem hMem_hIdU_pt {p : SpaceX} {x : HSet} :
    p ∈ hMem x hIdU ↔ ∃ q : ℚ, p.val.1 < (q : ℝ) ∧ p ∈ hEq x (hRatClass q) := by
  unfold hIdU; exact hMem_mk_iff

private theorem hMem_hIdL_q {p : SpaceX} {q : ℚ} :
    p ∈ hMem (hRatClass q) hIdL ↔ (q : ℝ) < p.val.1 := by
  rw [hMem_hIdL_pt]
  exact ⟨fun ⟨s, hs, he⟩ => (hEq_hRatClass_pt.mp he) ▸ hs, fun h => ⟨q, h, mem_hEq_r p _⟩⟩

private theorem hMem_hIdU_q {p : SpaceX} {q : ℚ} :
    p ∈ hMem (hRatClass q) hIdU ↔ p.val.1 < (q : ℝ) := by
  rw [hMem_hIdU_pt]
  exact ⟨fun ⟨s, hs, he⟩ => (hEq_hRatClass_pt.mp he) ▸ hs, fun h => ⟨q, h, mem_hEq_r p _⟩⟩

private theorem eval_b_ne_top : eval Fin.elim0 bSentence ≠ ⊤ := by
  intro htop
  let env5 : Fin 5 → HSet :=
    consEnv hIdReal (consEnv (hRatEmbed 0) (consEnv (hRatClass 0)
      (consEnv hRatSet (consEnv hOmega Fin.elim0))))
  have hb_at : ∀ p : SpaceX, p ∈ eval env5 (.imp (isDedekindReal 4 3 0)
      (.imp (.not (.eq 0 1)) (.or (realLe 3 0 1) (realLe 3 1 0)))) := fun p => by
    have h0 : p ∈ eval Fin.elim0 bSentence := by rw [htop]; trivial
    have h1 := mem_hMP (mem_hAll h0 hOmega) (by rw [eval_isOmega]; exact mem_hEq_r p _)
    have h2 := mem_hMP (mem_hAll h1 hRatSet) (by rw [eval_isRatSet _ _ _ rfl]; exact mem_hEq_r p _)
    have h3 := mem_hMP (mem_hAll h2 (hRatClass 0))
      (by rw [eval_isRatZero _ _ _ rfl]; exact mem_hEq_r p _)
    have h4 := mem_hMP (mem_hAll h3 (hRatEmbed 0))
      (by rw [eval_isRatEmbed _ _ _ _ _ 0 rfl rfl rfl]; exact mem_hEq_r p _)
    exact mem_hAll h4 hIdReal
  have hisReal : (⊤ : Ω) ≤ eval env5 (isDedekindReal 4 3 0) := fun p _ => by
    refine mem_hEx hIdL (mem_hEx hIdU ⟨by rw [eval_isOrdPair]; exact mem_hEq_r p _, ?_⟩)
    have hcut : (⊤ : Ω) ≤ eval (consEnv hIdU (consEnv hIdL env5)) (isDedekindCut 6 5 1 0) := by
      refine le_inf (le_inf ?_ ?_) (le_inf (le_inf ?_ ?_) (le_inf ?_ (le_inf ?_ (le_inf ?_ ?_))))
      · exact le_iInf fun z => le_himp_iff.mpr fun y ⟨_, hz⟩ =>
          let ⟨q, _, hq⟩ := hMem_hIdL_pt.mp hz; hMem_hRatSet_pt.mpr ⟨q, hq⟩
      · exact le_iInf fun z => le_himp_iff.mpr fun y ⟨_, hz⟩ =>
          let ⟨q, _, hq⟩ := hMem_hIdU_pt.mp hz; hMem_hRatSet_pt.mpr ⟨q, hq⟩
      · intro y _
        rcases exists_rat_btwn (sub_one_lt y.val.1) with ⟨q, _, hq⟩
        exact mem_hEx (hRatClass q) ⟨hMem_hRatSet_q y q, hMem_hIdL_q.mpr hq⟩
      · intro y _
        rcases exists_rat_btwn (lt_add_one y.val.1) with ⟨q, hq, _⟩
        exact mem_hEx (hRatClass q) ⟨hMem_hRatSet_q y q, hMem_hIdU_q.mpr hq⟩
      · refine le_iInf fun z => le_himp_iff.mpr fun y ⟨_, hz⟩ => ?_
        rcases hMem_hRatSet_pt.mp hz with ⟨q, hzq⟩
        exact (hIff_pt
          (fun t ht hm => by
            rcases exists_rat_btwn (hMem_hIdL_q.mp (mem_hMem_l ht hm)) with ⟨r, hqr, hrt⟩
            refine mem_hEx (hRatClass r) ⟨hMem_hRatSet_q t r, ?_, hMem_hIdL_q.mpr hrt⟩
            exact eval_congr1 _ _ (mem_hEq_s ht)
              ((eval_ratClassLt_pt rfl rfl rfl).mpr (by exact_mod_cast hqr)))
          (fun t ht hex => by
            rcases mem_hEx_e hex with ⟨a, ha, hlt, ham⟩
            rcases hMem_hRatSet_pt.mp ha with ⟨r, har⟩
            have hqr : q < r := (eval_ratClassLt_pt rfl rfl rfl).mp
              (eval_congr1 _ _ ht (mem_eval_congr0 har hlt))
            exact mem_hMem_l (mem_hEq_s ht) (hMem_hIdL_q.mpr
              (lt_trans (by exact_mod_cast hqr) (hMem_hIdL_q.mp (mem_hMem_l har ham)))))) hzq
      · refine le_iInf fun z => le_himp_iff.mpr fun y ⟨_, hz⟩ => ?_
        rcases hMem_hRatSet_pt.mp hz with ⟨q, hzq⟩
        exact (hIff_pt
          (fun t ht hm => by
            rcases exists_rat_btwn (hMem_hIdU_q.mp (mem_hMem_l ht hm)) with ⟨r, htr, hrq⟩
            refine mem_hEx (hRatClass r) ⟨hMem_hRatSet_q t r, ?_, hMem_hIdU_q.mpr htr⟩
            exact eval_congr1 _ _ (mem_hEq_s ht)
              ((eval_ratClassLt_pt rfl rfl rfl).mpr (by exact_mod_cast hrq)))
          (fun t ht hex => by
            rcases mem_hEx_e hex with ⟨a, ha, hlt, ham⟩
            rcases hMem_hRatSet_pt.mp ha with ⟨r, har⟩
            have hrq : r < q := (eval_ratClassLt_pt rfl rfl rfl).mp
              (eval_congr1 _ _ ht (mem_eval_congr0 har hlt))
            exact mem_hMem_l (mem_hEq_s ht) (hMem_hIdU_q.mpr
              (lt_trans (hMem_hIdU_q.mp (mem_hMem_l har ham)) (by exact_mod_cast hrq))))) hzq
      · refine le_iInf fun z => le_himp_iff.mpr (le_himp_iff.mpr fun y ⟨⟨_, hz⟩, hL, hU⟩ => ?_)
        rcases hMem_hRatSet_pt.mp hz with ⟨q, hzq⟩
        exact lt_asymm (hMem_hIdL_q.mp (mem_hMem_l hzq hL)) (hMem_hIdU_q.mp (mem_hMem_l hzq hU))
      · refine le_iInf fun z1 => le_himp_iff.mpr (le_iInf fun z2 => le_himp_iff.mpr
          (le_himp_iff.mpr fun y ⟨⟨⟨_, hz1⟩, hz2⟩, hlt⟩ => ?_))
        rcases hMem_hRatSet_pt.mp hz1 with ⟨q1, hq1⟩
        rcases hMem_hRatSet_pt.mp hz2 with ⟨q2, hq2⟩
        have h12 : q1 < q2 := (eval_ratClassLt_pt rfl rfl rfl).mp
          (eval_congr1 _ _ hq1 (mem_eval_congr0 hq2 hlt))
        rcases lt_or_ge (q1 : ℝ) y.val.1 with hl | hu
        · exact Or.inl (mem_hMem_l (mem_hEq_s hq1) (hMem_hIdL_q.mpr hl))
        · exact Or.inr (mem_hMem_l (mem_hEq_s hq2)
            (hMem_hIdU_q.mpr (lt_of_le_of_lt hu (by exact_mod_cast h12))))
    exact hcut trivial
  have hnot0 : (⊤ : Ω) ≤ eval env5 (.not (.eq 0 1)) := le_himp_iff.mpr fun p ⟨_, hp⟩ => by
    have hpt0 : ∀ z : SpaceX, z ∈ hEq hIdReal (hRatEmbed 0) → z.val.1 = 0 := fun z hz => by
      rcases mem_hOrdPair_inj hz with ⟨hl, hu⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · rcases exists_rat_btwn hneg with ⟨q, h1, h2⟩
        have hq0 : (0 : ℚ) < q := hMem_hRatEmbedU_q.mp (mem_hMem_r hu (hMem_hIdU_q.mpr h1))
        have hq0r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
        linarith
      · rcases exists_rat_btwn hpos with ⟨q, h1, h2⟩
        have hq0 : q < 0 := hMem_hRatEmbedL_q.mp (mem_hMem_r hl (hMem_hIdL_q.mpr h2))
        have hq0r : (q : ℝ) < 0 := by exact_mod_cast hq0
        linarith
    rcases spaceX_cases p with ⟨r, rfl⟩ | ⟨r, hr, rfl⟩
    · rcases open_mem_band hp with ⟨ε, hε, hband⟩
      have h1 := hpt0 (ptF (r + ε / 2)) (hband (ptF_mem_band ⟨by linarith, by linarith⟩))
      have h2 := hpt0 (ptF (r - ε / 2)) (hband (ptF_mem_band ⟨by linarith, by linarith⟩))
      change r + ε / 2 = 0 at h1; change r - ε / 2 = 0 at h2; linarith
    · exact hr (hpt0 (ptT r hr) hp)
  have hdec : ptF 0 ∈ eval env5 (.or (realLe 3 0 1) (realLe 3 1 0)) :=
    mem_hMP (mem_hMP (hb_at (ptF 0)) (hisReal trivial)) (hnot0 trivial)
  rcases hdec with hle | hge
  · rcases open_mem_band hle with ⟨ε, hε, hband⟩
    rcases exists_rat_btwn (show (0 : ℝ) < ε / 2 by linarith) with ⟨q, hq1, hq2⟩
    have hlt : ptF (ε / 2) ∈ eval env5 (realLt 3 1 0) :=
      mem_hEx (hRatEmbedL 0) (mem_hEx (hRatEmbedU 0) (mem_hEx hIdL (mem_hEx hIdU
        ⟨by rw [eval_isOrdPair]; exact mem_hEq_r _ _,
          by rw [eval_isOrdPair]; exact mem_hEq_r _ _,
          mem_hEx (hRatClass q) ⟨hMem_hRatSet_q _ q,
            hMem_hRatEmbedU_q.mpr (by exact_mod_cast hq1), hMem_hIdL_q.mpr hq2⟩⟩)))
    exact mem_hMP (hband (ptF_mem_band ⟨by linarith, by linarith⟩)) hlt
  · rcases open_mem_band hge with ⟨ε, hε, hband⟩
    rcases exists_rat_btwn (show -(ε / 2) < (0 : ℝ) by linarith) with ⟨q, hq1, hq2⟩
    have hlt : ptF (-(ε / 2)) ∈ eval env5 (realLt 3 0 1) :=
      mem_hEx hIdL (mem_hEx hIdU (mem_hEx (hRatEmbedL 0) (mem_hEx (hRatEmbedU 0)
        ⟨by rw [eval_isOrdPair]; exact mem_hEq_r _ _,
          by rw [eval_isOrdPair]; exact mem_hEq_r _ _,
          mem_hEx (hRatClass q) ⟨hMem_hRatSet_q _ q,
            hMem_hIdU_q.mpr hq1, hMem_hRatEmbedL_q.mpr (by exact_mod_cast hq2)⟩⟩)))
    exact mem_hMP (hband (ptF_mem_band ⟨by linarith, by linarith⟩)) hlt

end OMA.P_mo_488800

/-- Disproof of MathOverflow 488800: in full Intuitionistic Zermelo-Fraenkel set theory (`IZF`),
`WLLPO ∧ A` does not imply `B` (without excluded middle and without countable choice), as witnessed
by the Heyting-valued model `V^(Opens X')` over the locally connected space
`X' = (ℝ × Bool) \ {(0, true)}`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488800.main) := by
  intro hprov
  have hs := OMA.P_mo_488800.eval_sound hprov Fin.elim0
  change (⊤ : OMA.P_mo_488800.Ω) ≤
    (OMA.P_mo_488800.eval Fin.elim0 OMA.S_mo_488800.wllpoSentence ⊓
      OMA.P_mo_488800.eval Fin.elim0 OMA.S_mo_488800.aSentence) ⇨
      OMA.P_mo_488800.eval Fin.elim0 OMA.S_mo_488800.bSentence at hs
  rw [OMA.P_mo_488800.eval_wllpo, OMA.P_mo_488800.eval_a, top_inf_eq, top_himp] at hs
  exact OMA.P_mo_488800.eval_b_ne_top (top_unique hs)
