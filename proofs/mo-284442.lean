import OMAStatements.S_mo_284442
import Mathlib

namespace OMA.S_mo_284442

private abbrev F2 := FreeGroup Bool
private abbrev C2 := Multiplicative (ZMod 2)
private abbrev G0 := F2 × C2

private def aF : F2 := FreeGroup.of false
private def bF : F2 := FreeGroup.of true
private def cE : C2 := Multiplicative.ofAdd (1 : ZMod 2)

private lemma cE_ne_one : cE ≠ (1 : C2) := by
  intro h
  have : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h
  revert this; decide

private lemma cE_mul_self : cE * cE = (1 : C2) := by
  change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd (0 : ZMod 2)
  congr 1

private lemma prod_inv_mk (w : F2) (ε : C2) : (w, ε)⁻¹ = (w⁻¹, ε⁻¹) := rfl

private lemma cE_inv : cE⁻¹ = cE := by
  apply inv_eq_of_mul_eq_one_right
  exact cE_mul_self

private lemma c2_cases (ε : C2) : ε = 1 ∨ ε = cE := by
  have hx : Multiplicative.toAdd ε = 0 ∨ Multiplicative.toAdd ε = 1 := by
    generalize Multiplicative.toAdd ε = x
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hx with h | h
  · left; exact Multiplicative.toAdd.injective (by simpa using h)
  · right; exact Multiplicative.toAdd.injective (by simpa [cE] using h)

private def genS : Finset G0 :=
  {(aF, 1), (aF⁻¹, 1), (bF, 1), (bF⁻¹, 1), (bF, cE), (bF⁻¹, cE)}

private lemma genS_symm : ∀ s ∈ genS, s⁻¹ ∈ genS := by
  intro s hs
  simp only [genS, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [prod_inv_mk, cE_inv]

private lemma genS_closure : Subgroup.closure (genS : Set G0) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨w, ε⟩ _
  have ha : (aF, (1 : C2)) ∈ Subgroup.closure (genS : Set G0) :=
    Subgroup.subset_closure (by simp [genS])
  have hb : (bF, (1 : C2)) ∈ Subgroup.closure (genS : Set G0) :=
    Subgroup.subset_closure (by simp [genS])
  have hbc : (bF, cE) ∈ Subgroup.closure (genS : Set G0) :=
    Subgroup.subset_closure (by simp [genS])
  have hc : ((1 : F2), cE) ∈ Subgroup.closure (genS : Set G0) := by
    have hmul := Subgroup.mul_mem _ (Subgroup.inv_mem _ hb) hbc
    simpa [prod_inv_mk, Prod.mk_mul_mk] using hmul
  have hw : ∀ u : F2, (u, (1 : C2)) ∈ Subgroup.closure (genS : Set G0) := by
    intro u
    induction u using FreeGroup.induction_on with
    | C1 => exact Subgroup.one_mem _
    | of x => cases x <;> [exact ha; exact hb]
    | inv_of x _ =>
      cases x
      · simpa [prod_inv_mk, aF] using Subgroup.inv_mem _ ha
      · simpa [prod_inv_mk, bF] using Subgroup.inv_mem _ hb
    | mul x y hx hy =>
      simpa [Prod.mk_mul_mk] using Subgroup.mul_mem _ hx hy
  have hε : ((1 : F2), ε) ∈ Subgroup.closure (genS : Set G0) := by
    rcases c2_cases ε with rfl | rfl
    · exact Subgroup.one_mem _
    · exact hc
  simpa [Prod.mk_mul_mk] using Subgroup.mul_mem _ (hw w) hε

-- Longest common prefix length for lists
private def lcp {α : Type*} [DecidableEq α] : List α → List α → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: xs, b :: ys => if a = b then lcp xs ys + 1 else 0

private lemma lcp_le_left {α : Type*} [DecidableEq α] : ∀ (L₁ L₂ : List α), lcp L₁ L₂ ≤ L₁.length
  | [], _ => by simp [lcp]
  | _ :: _, [] => by simp [lcp]
  | a :: xs, b :: ys => by
    simp only [lcp, List.length_cons]
    split_ifs
    · exact Nat.add_le_add_right (lcp_le_left xs ys) 1
    · omega

private lemma lcp_le_right {α : Type*} [DecidableEq α] : ∀ (L₁ L₂ : List α), lcp L₁ L₂ ≤ L₂.length
  | [], _ => by simp [lcp]
  | _ :: _, [] => by simp [lcp]
  | a :: xs, b :: ys => by
    simp only [lcp, List.length_cons]
    split_ifs
    · exact Nat.add_le_add_right (lcp_le_right xs ys) 1
    · omega

private lemma lcp_comm {α : Type*} [DecidableEq α] : ∀ (L₁ L₂ : List α), lcp L₁ L₂ = lcp L₂ L₁
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: xs, b :: ys => by
    simp only [lcp]
    by_cases h : a = b
    · subst h; simp [lcp_comm xs ys]
    · simp [h, Ne.symm h]

private lemma lcp_nil_right {α : Type*} [DecidableEq α] : ∀ (L : List α), lcp L [] = 0
  | [] => rfl
  | _ :: _ => rfl

private lemma min_lcp_le {α : Type*} [DecidableEq α] :
    ∀ (L₁ L₂ L₃ : List α), min (lcp L₁ L₂) (lcp L₂ L₃) ≤ lcp L₁ L₃
  | [], _, _ => by simp [lcp]
  | _, [], _ => by simp [lcp, lcp_nil_right]
  | _, _, [] => by simp [lcp, lcp_nil_right]
  | a :: xs, b :: ys, c :: zs => by
    simp only [lcp]
    by_cases hab : a = b <;> by_cases hbc : b = c
    · subst hab; subst hbc
      simp only [ite_true]
      have ih := min_lcp_le xs ys zs
      omega
    · simp only [if_pos hab, if_neg hbc]; exact (min_le_right _ _).trans (Nat.zero_le _)
    · simp only [if_neg hab, if_pos hbc]; exact (min_le_left _ _).trans (Nat.zero_le _)
    · simp only [if_neg hab, if_neg hbc]; exact (min_le_left _ _).trans (Nat.zero_le _)

private lemma lcp_eq_length_iff_prefix {α : Type*} [DecidableEq α] :
    ∀ (L₁ L₂ : List α), lcp L₁ L₂ = L₁.length ↔ L₁ <+: L₂
  | [], L₂ => by simp [lcp]
  | a :: xs, [] => by simp [lcp]
  | a :: xs, b :: ys => by
    simp only [lcp, List.length_cons, List.cons_prefix_cons]
    by_cases h : a = b
    · subst h
      simp only [ite_true, true_and, Nat.add_right_cancel_iff]
      exact lcp_eq_length_iff_prefix xs ys
    · simp [h]

private lemma isReduced_tail {α : Type*} {a : α × Bool} {L : List (α × Bool)}
    (h : FreeGroup.IsReduced (a :: L)) : FreeGroup.IsReduced L := by
  exact List.isChain_cons.mp h |>.2

private lemma isReduced_invRev_append {α : Type*} [DecidableEq α] :
    ∀ (L₁ L₂ : List (α × Bool)), FreeGroup.IsReduced L₁ → FreeGroup.IsReduced L₂ →
      (match L₁, L₂ with
        | a :: _, b :: _ => a ≠ b
        | _, _ => True) →
      FreeGroup.IsReduced (FreeGroup.invRev L₁ ++ L₂) := by
  intro L₁ L₂ h₁ h₂ hne
  have h1' : FreeGroup.IsReduced (FreeGroup.invRev L₁) := by
    rw [FreeGroup.isReduced_iff_reduce_eq, FreeGroup.reduce_invRev,
      FreeGroup.isReduced_iff_reduce_eq.mp h₁]
  cases L₁ with
  | nil => simpa [FreeGroup.invRev] using h₂
  | cons a xs =>
    cases L₂ with
    | nil => simpa [FreeGroup.invRev] using h1'
    | cons b ys =>
      unfold FreeGroup.IsReduced
      rw [List.isChain_append]
      refine ⟨h1', h₂, ?_⟩
      intro x hx y hy
      have hx' : x = (a.1, !a.2) := by
        have hlast : (FreeGroup.invRev (a :: xs)).getLast? = some (a.1, !a.2) := by
          simp [FreeGroup.invRev, List.getLast?_concat]
        rw [hlast] at hx
        exact Option.some.inj hx.symm
      have hy' : y = b := Option.some.inj hy.symm
      subst hx'; subst hy'
      intro h1
      rcases a with ⟨a1, a2⟩
      rcases y with ⟨b1, b2⟩
      dsimp at h1 ⊢
      subst h1
      cases a2 <;> cases b2 <;> simp_all

private lemma length_reduce_invRev_append {α : Type*} [DecidableEq α] :
    ∀ (L₁ L₂ : List (α × Bool)), FreeGroup.IsReduced L₁ → FreeGroup.IsReduced L₂ →
      (FreeGroup.reduce (FreeGroup.invRev L₁ ++ L₂)).length + 2 * lcp L₁ L₂ =
        L₁.length + L₂.length
  | [], L₂, _, h₂ => by
    simp [FreeGroup.invRev, lcp, h₂.reduce_eq]
  | L₁, [], h₁, _ => by
    have h1' : FreeGroup.IsReduced (FreeGroup.invRev L₁) := by
      rw [FreeGroup.isReduced_iff_reduce_eq, FreeGroup.reduce_invRev,
        FreeGroup.isReduced_iff_reduce_eq.mp h₁]
    rw [List.append_nil, h1'.reduce_eq]
    simp [lcp_nil_right, FreeGroup.invRev]
  | a :: xs, b :: ys, h₁, h₂ => by
    by_cases hab : a = b
    · subst hab
      have hred : FreeGroup.reduce (FreeGroup.invRev (a :: xs) ++ (a :: ys)) =
          FreeGroup.reduce (FreeGroup.invRev xs ++ ys) := by
        have hmk : FreeGroup.mk (FreeGroup.invRev (a :: xs) ++ (a :: ys)) =
            FreeGroup.mk (FreeGroup.invRev xs ++ ys) := by
          rw [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
          have h1 : FreeGroup.mk (a :: xs) = FreeGroup.mk [a] * FreeGroup.mk xs :=
            (FreeGroup.mul_mk (L₁ := [a]) (L₂ := xs)).symm
          have h2 : FreeGroup.mk (a :: ys) = FreeGroup.mk [a] * FreeGroup.mk ys :=
            (FreeGroup.mul_mk (L₁ := [a]) (L₂ := ys)).symm
          rw [h1, h2]
          group
        exact FreeGroup.reduce.sound hmk
      rw [hred]
      simp only [lcp, ite_true, List.length_cons]
      have ih := length_reduce_invRev_append xs ys (isReduced_tail h₁) (isReduced_tail h₂)
      omega
    · have hred_app := isReduced_invRev_append (a :: xs) (b :: ys) h₁ h₂ hab
      rw [hred_app.reduce_eq]
      simp only [lcp, hab, ite_false, mul_zero, add_zero, List.length_append, List.length_cons,
        FreeGroup.invRev, List.length_map, List.length_reverse]

private lemma norm_inv_mul_eq (x y : F2) :
    (x⁻¹ * y).norm + 2 * lcp x.toWord y.toWord = x.norm + y.norm := by
  change (FreeGroup.toWord (x⁻¹ * y)).length + 2 * lcp x.toWord y.toWord =
    x.toWord.length + y.toWord.length
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_inv]
  exact length_reduce_invRev_append x.toWord y.toWord
    FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord

private lemma freeGroup_four_point (u v w z : F2) :
    (u⁻¹ * v).norm + (w⁻¹ * z).norm ≤
      max ((u⁻¹ * w).norm + (v⁻¹ * z).norm) ((u⁻¹ * z).norm + (v⁻¹ * w).norm) := by
  let x := u⁻¹ * v
  let y := u⁻¹ * w
  let t := u⁻¹ * z
  have hxy : x⁻¹ * y = v⁻¹ * w := by dsimp [x, y]; group
  have hxt : x⁻¹ * t = v⁻¹ * z := by dsimp [x, t]; group
  have hyt : y⁻¹ * t = w⁻¹ * z := by dsimp [y, t]; group
  change x.norm + (w⁻¹ * z).norm ≤ max (y.norm + (v⁻¹ * z).norm) (t.norm + (v⁻¹ * w).norm)
  rw [← hxy, ← hxt, ← hyt]
  have h1 := norm_inv_mul_eq y t
  have h2 := norm_inv_mul_eq x t
  have h3 := norm_inv_mul_eq x y
  have hmin := min_lcp_le y.toWord x.toWord t.toWord
  rw [lcp_comm y.toWord x.toWord] at hmin
  rcases le_total (lcp x.toWord y.toWord) (lcp x.toWord t.toWord) with hle | hle
  · rw [min_eq_left hle] at hmin
    exact le_trans (by omega) (le_max_right _ _)
  · rw [min_eq_right hle] at hmin
    exact le_trans (by omega) (le_max_left _ _)

-- Properties of the Cayley graph distance on G0
private abbrev CG := cayleyGraph genS

private lemma cg_adj_iff (g h : G0) :
    CG.Adj g h ↔ g⁻¹ * h ∈ genS := by
  constructor
  · rintro ⟨_, h1 | h2⟩
    · exact h1
    · have hinv := genS_symm _ h2
      simpa [mul_inv_rev] using hinv
  · intro hs
    refine ⟨?_, Or.inl hs⟩
    intro heq
    subst heq
    rw [inv_mul_cancel] at hs
    have h1 : ((1 : F2), (1 : C2)) ∉ genS := by
      simp only [genS, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; exact FreeGroup.one_ne_of false h.1
      · intro h; exact FreeGroup.one_ne_of false (by simpa [aF] using congrArg Inv.inv h.1)
      · intro h; exact FreeGroup.one_ne_of true h.1
      · intro h; exact FreeGroup.one_ne_of true (by simpa [bF] using congrArg Inv.inv h.1)
      · intro h; exact cE_ne_one h.2.symm
      · intro h; exact cE_ne_one h.2.symm
    exact h1 hs

private lemma cg_reachable_one (g : G0) : CG.Reachable 1 g := by
  have hmem : g ∈ Subgroup.closure (genS : Set G0) := by rw [genS_closure]; trivial
  induction hmem using Subgroup.closure_induction with
  | mem x hx =>
    exact SimpleGraph.Adj.reachable ((cg_adj_iff 1 x).mpr (by simpa using hx))
  | one => exact SimpleGraph.Reachable.refl 1
  | mul x y _ _ ihx ihy =>
    have hmul : CG.Reachable x (x * y) := by
      obtain ⟨p⟩ := ihy
      let fMap : CG →g CG := ⟨fun z => x * z, fun {u v} huv => by
        rw [cg_adj_iff] at huv ⊢; simpa [mul_inv_rev, mul_assoc] using huv⟩
      exact ⟨(p.map fMap).copy (mul_one x) rfl⟩
    exact ihx.trans hmul
  | inv x _ ihx =>
    obtain ⟨p⟩ := ihx
    have hinv : CG.Reachable x⁻¹ 1 := by
      let fMap : CG →g CG := ⟨fun z => x⁻¹ * z, fun {u v} huv => by
        rw [cg_adj_iff] at huv ⊢; simpa [mul_inv_rev, mul_assoc] using huv⟩
      exact ⟨(p.map fMap).copy (mul_one x⁻¹) (inv_mul_cancel x)⟩
    exact hinv.symm

private lemma cg_connected : CG.Connected :=
  ⟨fun u v => (cg_reachable_one u).symm.trans (cg_reachable_one v)⟩

private lemma cg_dist_left_le (g u v : G0) : CG.dist (g * u) (g * v) ≤ CG.dist u v := by
  obtain ⟨p, hp⟩ := (cg_connected u v).exists_walk_length_eq_dist
  let fMap : CG →g CG := ⟨fun z => g * z, fun {x y} hxy => by
    rw [cg_adj_iff] at hxy ⊢; simpa [mul_inv_rev, mul_assoc] using hxy⟩
  exact (SimpleGraph.dist_le (p.map fMap)).trans_eq (by rw [SimpleGraph.Walk.length_map, hp])

private lemma cg_dist_left_inv (g u v : G0) : CG.dist (g * u) (g * v) = CG.dist u v := by
  apply le_antisymm (cg_dist_left_le g u v)
  have h := cg_dist_left_le g⁻¹ (g * u) (g * v)
  simpa [inv_mul_cancel_left] using h

private lemma cg_dist_eq_one (u v : G0) : CG.dist u v = CG.dist 1 (u⁻¹ * v) := by
  rw [← cg_dist_left_inv u 1 (u⁻¹ * v), mul_one, mul_inv_cancel_left]

private def hasB (w : F2) : Prop := ∃ t : Bool, (true, t) ∈ w.toWord

private lemma red_step_length_parity {α : Type*} {L₁ L₂ : List (α × Bool)}
    (h : FreeGroup.Red.Step L₁ L₂) : L₁.length = L₂.length + 2 := by
  cases h
  simp; omega

private lemma red_length_le_and_parity {α : Type*} {L₁ L₂ : List (α × Bool)}
    (h : FreeGroup.Red L₁ L₂) : L₂.length ≤ L₁.length ∧ L₁.length % 2 = L₂.length % 2 := by
  induction h with
  | refl => exact ⟨le_rfl, rfl⟩
  | tail _ hstep ih =>
    have hl := red_step_length_parity hstep
    omega

private def stepToLetter (s : G0) : Bool × Bool :=
  if s.1 = aF then (false, true)
  else if s.1 = aF⁻¹ then (false, false)
  else if s.1 = bF then (true, true)
  else (true, false)

private lemma stepToLetter_mk (s : G0) (hs : s ∈ genS) :
    FreeGroup.mk [stepToLetter s] = s.1 := by
  simp only [genS, Finset.mem_insert, Finset.mem_singleton] at hs
  have h1 : aF ≠ aF⁻¹ := by
    intro h; have := congrArg FreeGroup.toWord h; simp [aF, FreeGroup.toWord_of, FreeGroup.toWord_inv, FreeGroup.invRev] at this
  have h2 : bF ≠ aF := by
    intro h; have := congrArg FreeGroup.toWord h; simp [aF, bF, FreeGroup.toWord_of] at this
  have h3 : bF ≠ aF⁻¹ := by
    intro h; have := congrArg FreeGroup.toWord h; simp [aF, bF, FreeGroup.toWord_of, FreeGroup.toWord_inv, FreeGroup.invRev] at this
  have h4 : bF⁻¹ ≠ aF := by
    intro h; have := congrArg FreeGroup.toWord h; simp [aF, bF, FreeGroup.toWord_of, FreeGroup.toWord_inv, FreeGroup.invRev] at this
  have h5 : bF⁻¹ ≠ aF⁻¹ := by
    intro h; have := congrArg FreeGroup.toWord h; simp [aF, bF, FreeGroup.toWord_of, FreeGroup.toWord_inv, FreeGroup.invRev] at this
  have h6 : bF⁻¹ ≠ bF := by
    intro h; have := congrArg FreeGroup.toWord h; simp [bF, FreeGroup.toWord_of, FreeGroup.toWord_inv, FreeGroup.invRev] at this
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [stepToLetter, ite_true]; rfl
  · simp only [stepToLetter, h1.symm, ite_false, ite_true]
    simp [aF, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
  · simp only [stepToLetter, h2, h3, ite_false, ite_true]; rfl
  · simp only [stepToLetter, h4, h5, h6, ite_false]
    simp [bF, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
  · simp only [stepToLetter, h2, h3, ite_false, ite_true]; rfl
  · simp only [stepToLetter, h4, h5, h6, ite_false]
    simp [bF, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]

private lemma stepToLetter_hasB_of_cE (s : G0) (hs : s ∈ genS) (hc : s.2 = cE) :
    (stepToLetter s).1 = true := by
  simp only [genS, Finset.mem_insert, Finset.mem_singleton] at hs
  have h2 : bF ≠ aF := by
    intro h; have := congrArg FreeGroup.toWord h; simp [aF, bF, FreeGroup.toWord_of] at this
  have h3 : bF ≠ aF⁻¹ := by
    intro h; have := congrArg FreeGroup.toWord h; simp [aF, bF, FreeGroup.toWord_of, FreeGroup.toWord_inv, FreeGroup.invRev] at this
  have h4 : bF⁻¹ ≠ aF := by
    intro h; have := congrArg FreeGroup.toWord h; simp [aF, bF, FreeGroup.toWord_of, FreeGroup.toWord_inv, FreeGroup.invRev] at this
  have h5 : bF⁻¹ ≠ aF⁻¹ := by
    intro h; have := congrArg FreeGroup.toWord h; simp [aF, bF, FreeGroup.toWord_of, FreeGroup.toWord_inv, FreeGroup.invRev] at this
  have h6 : bF⁻¹ ≠ bF := by
    intro h; have := congrArg FreeGroup.toWord h; simp [bF, FreeGroup.toWord_of, FreeGroup.toWord_inv, FreeGroup.invRev] at this
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hc cE_ne_one.symm
  · exact absurd hc cE_ne_one.symm
  · exact absurd hc cE_ne_one.symm
  · exact absurd hc cE_ne_one.symm
  · simp [stepToLetter, h2, h3]
  · simp [stepToLetter, h4, h5, h6]

private lemma walk_to_word {u v : G0} (p : CG.Walk u v) :
    ∃ L : List (Bool × Bool), L.length = p.length ∧ FreeGroup.mk L = (u⁻¹ * v).1 ∧
      ((u⁻¹ * v).2 = cE → ∃ t : Bool, (true, t) ∈ L) := by
  induction p with
  | nil =>
    exact ⟨[], rfl, by simp [FreeGroup.one_eq_mk], fun h => absurd (by simpa using h) cE_ne_one.symm⟩
  | @cons u w v huv q ih =>
    rcases ih with ⟨L, hlen, hmk, hce⟩
    have hs : u⁻¹ * w ∈ genS := (cg_adj_iff u w).mp huv
    refine ⟨stepToLetter (u⁻¹ * w) :: L, by simp [hlen], ?_, ?_⟩
    · have hmul : (u⁻¹ * v).1 = (u⁻¹ * w).1 * (w⁻¹ * v).1 := by
        simp [Prod.fst_mul, ← mul_assoc]
      rw [hmul, ← stepToLetter_mk (u⁻¹ * w) hs, ← hmk]
      change FreeGroup.mk ([stepToLetter (u⁻¹ * w)] ++ L) = _
      rw [FreeGroup.mul_mk]
    · intro h2
      have hmul2 : (u⁻¹ * v).2 = (u⁻¹ * w).2 * (w⁻¹ * v).2 := by
        simp [Prod.snd_mul, ← mul_assoc]
      rw [hmul2] at h2
      rcases c2_cases (u⁻¹ * w).2 with hstep1 | hstepc
      · rw [hstep1, one_mul] at h2
        rcases hce h2 with ⟨t, ht⟩
        exact ⟨t, List.mem_cons_of_mem _ ht⟩
      · have htrue := stepToLetter_hasB_of_cE (u⁻¹ * w) hs hstepc
        refine ⟨(stepToLetter (u⁻¹ * w)).2, ?_⟩
        rw [← htrue]
        exact List.mem_cons_self

private lemma norm_le_cg_dist (w : F2) (ε : C2) : w.norm ≤ CG.dist 1 (w, ε) := by
  obtain ⟨p, hp⟩ := (cg_reachable_one (w, ε)).exists_walk_length_eq_dist
  obtain ⟨L, hlen, hmk, _⟩ := walk_to_word p
  have h1 : FreeGroup.mk L = w := by simpa using hmk
  rw [← hp, ← hlen, ← h1]
  exact FreeGroup.norm_mk_le

private lemma norm_add_two_le_cg_dist_of_not_hasB {w : F2} (hnB : ¬ hasB w) :
    w.norm + 2 ≤ CG.dist 1 (w, cE) := by
  obtain ⟨p, hp⟩ := (cg_reachable_one (w, cE)).exists_walk_length_eq_dist
  obtain ⟨L, hlen, hmk, hce⟩ := walk_to_word p
  have h1 : FreeGroup.mk L = w := by simpa using hmk
  have h2 : ∃ t : Bool, (true, t) ∈ L := hce (by simp)
  have hred : FreeGroup.Red L w.toWord := by
    rw [← h1, FreeGroup.toWord_mk]
    exact FreeGroup.reduce.red
  have ⟨hle, hpar⟩ := red_length_le_and_parity hred
  have hne : L.length ≠ w.toWord.length := by
    intro heq
    have hLw : L = w.toWord := by
      cases hred with
      | refl => rfl
      | tail h' hstep =>
        have hl1 := (red_length_le_and_parity h').1
        have hl2 := red_step_length_parity hstep
        omega
    rw [hLw] at h2
    exact hnB h2
  change w.toWord.length + 2 ≤ CG.dist 1 (w, cE)
  omega

private lemma word_walk_exists :
    ∀ (L : List (Bool × Bool)) (ε : C2),
      (ε = 1 ∨ ∃ t : Bool, (true, t) ∈ L) →
      ∃ p : CG.Walk (1 : G0) (FreeGroup.mk L, ε), p.length = L.length
  | [], ε, h => by
    rcases h with rfl | ⟨_, ht⟩
    · exact ⟨SimpleGraph.Walk.nil, rfl⟩
    · simp at ht
  | (x, b) :: L, ε, h => by
    by_cases hx : x = true
    · subst hx
      obtain ⟨q, hq⟩ := word_walk_exists L 1 (Or.inl rfl)
      let s : G0 := (if b then bF else bF⁻¹, ε)
      have hs : s ∈ genS := by
        rcases c2_cases ε with rfl | rfl <;> cases b <;> simp [s, genS]
      have hadj : CG.Adj 1 s := (cg_adj_iff 1 s).mpr (by simpa using hs)
      have hend : s * (FreeGroup.mk L, 1) = (FreeGroup.mk ((true, b) :: L), ε) := by
        apply Prod.ext
        · change (if b then bF else bF⁻¹) * FreeGroup.mk L = FreeGroup.mk ([(true, b)] ++ L)
          cases b
          · simp only [Bool.false_eq_true, ite_false, bF, FreeGroup.of, FreeGroup.inv_mk,
              FreeGroup.invRev, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
              List.map_nil, Bool.not_true, ← FreeGroup.mul_mk]
          · simp only [ite_true, bF, FreeGroup.of, ← FreeGroup.mul_mk]
        · simp [s]
      let fMap : CG →g CG := ⟨fun z => s * z, fun {u v} huv => by
        rw [cg_adj_iff] at huv ⊢; simpa [mul_inv_rev, mul_assoc] using huv⟩
      let hq' : CG.Walk s (FreeGroup.mk ((true, b) :: L), ε) :=
        (q.map fMap).copy (mul_one s) hend
      exact ⟨SimpleGraph.Walk.cons hadj hq', by simp [hq', hq]⟩
    · have hx' : x = false := by cases x <;> [rfl; contradiction]
      subst hx'
      have h' : ε = 1 ∨ ∃ t : Bool, (true, t) ∈ L := by
        rcases h with rfl | ⟨t, ht⟩
        · exact Or.inl rfl
        · rcases List.mem_cons.mp ht with h0 | h1
          · simp at h0
          · exact Or.inr ⟨t, h1⟩
      obtain ⟨q, hq⟩ := word_walk_exists L ε h'
      let s : G0 := (if b then aF else aF⁻¹, 1)
      have hs : s ∈ genS := by cases b <;> simp [s, genS]
      have hadj : CG.Adj 1 s := (cg_adj_iff 1 s).mpr (by simpa using hs)
      have hend : s * (FreeGroup.mk L, ε) = (FreeGroup.mk ((false, b) :: L), ε) := by
        apply Prod.ext
        · change (if b then aF else aF⁻¹) * FreeGroup.mk L = FreeGroup.mk ([(false, b)] ++ L)
          cases b
          · simp only [Bool.false_eq_true, ite_false, aF, FreeGroup.of, FreeGroup.inv_mk,
              FreeGroup.invRev, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
              List.map_nil, Bool.not_true, ← FreeGroup.mul_mk]
          · simp only [ite_true, aF, FreeGroup.of, ← FreeGroup.mul_mk]
        · simp [s]
      let fMap : CG →g CG := ⟨fun z => s * z, fun {u v} huv => by
        rw [cg_adj_iff] at huv ⊢; simpa [mul_inv_rev, mul_assoc] using huv⟩
      let hq' : CG.Walk s (FreeGroup.mk ((false, b) :: L), ε) :=
        (q.map fMap).copy (mul_one s) hend
      exact ⟨SimpleGraph.Walk.cons hadj hq', by simp [hq', hq]⟩

private lemma cg_dist_eq_norm_of_one_or_hasB (w : F2) (ε : C2) (h : ε = 1 ∨ hasB w) :
    CG.dist 1 (w, ε) = w.norm := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := word_walk_exists w.toWord ε h
    let p' : CG.Walk (1 : G0) (w, ε) := p.copy rfl (by rw [FreeGroup.mk_toWord])
    exact (SimpleGraph.dist_le p').trans_eq (by rw [SimpleGraph.Walk.length_copy]; exact hp)
  · exact norm_le_cg_dist w ε

private lemma cg_dist_le_norm_add_two (w : F2) (ε : C2) :
    CG.dist 1 (w, ε) ≤ w.norm + 2 := by
  rcases c2_cases ε with rfl | rfl
  · rw [cg_dist_eq_norm_of_one_or_hasB w 1 (Or.inl rfl)]; omega
  · let g0 : G0 := ((1 : F2), cE)
    have hadj1 : CG.Adj (1 : G0) (bF, cE) := (cg_adj_iff _ _).mpr (by simp [genS])
    have hadj2 : CG.Adj (bF, cE) g0 := by
      rw [cg_adj_iff]
      have heq : (bF, cE)⁻¹ * g0 = (bF⁻¹, 1) := by
        simp [g0, prod_inv_mk, Prod.mk_mul_mk, cE_inv, cE_mul_self]
      rw [heq]; simp [genS]
    let p1 : CG.Walk (1 : G0) g0 :=
      SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 SimpleGraph.Walk.nil)
    obtain ⟨q, hq⟩ := word_walk_exists w.toWord 1 (Or.inl rfl)
    let fMap : CG →g CG := ⟨fun z => g0 * z, fun {u v} huv => by
      rw [cg_adj_iff] at huv ⊢; simpa [mul_inv_rev, mul_assoc] using huv⟩
    let p2 : CG.Walk g0 (w, cE) :=
      (q.map fMap).copy (mul_one g0) (by
        apply Prod.ext
        · change (1 : F2) * FreeGroup.mk w.toWord = w
          rw [one_mul, FreeGroup.mk_toWord]
        · change cE * 1 = cE
          exact mul_one cE)
    have hle := SimpleGraph.dist_le (p1.append p2)
    have hlen : (p1.append p2).length = w.norm + 2 := by
      simp only [SimpleGraph.Walk.length_append, p1, p2, SimpleGraph.Walk.length_copy,
        SimpleGraph.Walk.length_map, hq, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
      change 0 + 1 + 1 + w.norm = w.norm + 2
      omega
    omega

private lemma cg_hyperbolic : FourPointHyperbolic CG := by
  refine ⟨4, fun u v w z => ?_⟩
  have hle : ∀ p q : G0, (p.1⁻¹ * q.1).norm ≤ CG.dist p q ∧ CG.dist p q ≤ (p.1⁻¹ * q.1).norm + 2 := by
    intro p q
    rw [cg_dist_eq_one]
    exact ⟨norm_le_cg_dist _ _, cg_dist_le_norm_add_two _ _⟩
  have hfp := freeGroup_four_point u.1 v.1 w.1 z.1
  have h1 := (hle u v).2
  have h2 := (hle w z).2
  have h3 := (hle u w).1
  have h4 := (hle v z).1
  have h5 := (hle u z).1
  have h6 := (hle v w).1
  rcases le_total ((u.1⁻¹ * w.1).norm + (v.1⁻¹ * z.1).norm)
      ((u.1⁻¹ * z.1).norm + (v.1⁻¹ * w.1).norm) with hm | hm
  · rw [max_eq_right hm] at hfp
    exact le_trans (by omega) (Nat.add_le_add_right (le_max_right _ _) 4)
  · rw [max_eq_left hm] at hfp
    exact le_trans (by omega) (Nat.add_le_add_right (le_max_left _ _) 4)

-- The infinite family of minimal points in cone (b, 1) ∩ cone (b, c)
private def zElt (n : ℕ) : G0 := (bF * aF ^ n * bF, 1)

private lemma toWord_zElt (n : ℕ) :
    (zElt n).1.toWord = [(true, true)] ++ List.replicate n (false, true) ++ [(true, true)] := by
  have hred : FreeGroup.IsReduced ([(true, true)] ++ List.replicate n (false, true) ++ [(true, true)]) := by
    unfold FreeGroup.IsReduced
    rw [List.isChain_append, List.isChain_append]
    refine ⟨⟨by simp, ?_, ?_⟩, by simp, ?_⟩
    · induction n with
      | zero => simp
      | succ m ih =>
        cases m with
        | zero => simp
        | succ k =>
          rw [List.replicate_succ, List.replicate_succ, List.isChain_cons_cons]
          exact ⟨by simp, by simpa [List.replicate_succ] using ih⟩
    · intro x hx y hy
      have hx' : x = (true, true) := (by simpa using hx : (true, true) = x).symm
      have hy' : y = (false, true) := by
        cases n with
        | zero => simp at hy
        | succ m => exact (by simpa [List.replicate_succ] using hy : (false, true) = y).symm
      subst hx'; subst hy'; simp
    · intro x hx y hy
      have hy' : y = (true, true) := (by simpa using hy : (true, true) = y).symm
      subst hy'
      have hx' : x = (true, true) ∨ x = (false, true) := by
        have hmem : x ∈ [(true, true)] ++ List.replicate n (false, true) :=
          List.mem_of_getLast? hx
        rcases List.mem_append.mp hmem with h1 | h2
        · left; simpa using h1
        · right; exact List.eq_of_mem_replicate h2
      rcases hx' with rfl | rfl <;> simp
  have hmk : FreeGroup.mk ([(true, true)] ++ List.replicate n (false, true) ++ [(true, true)]) =
      bF * aF ^ n * bF := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
    have ha_pow : FreeGroup.mk (List.replicate n (false, true)) = aF ^ n := by
      rw [aF, ← FreeGroup.toWord_of_pow false n, FreeGroup.mk_toWord]
    rw [ha_pow]
    rfl
  rw [show (zElt n).1 = bF * aF ^ n * bF from rfl, ← hmk, FreeGroup.toWord_mk, hred.reduce_eq]

private lemma norm_zElt (n : ℕ) : (zElt n).1.norm = n + 2 := by
  change (zElt n).1.toWord.length = n + 2
  rw [toWord_zElt]
  simp

private lemma toWord_anb (n : ℕ) :
    (aF ^ n * bF).toWord = List.replicate n (false, true) ++ [(true, true)] := by
  have hred : FreeGroup.IsReduced (List.replicate n (false, true) ++ [(true, true)]) := by
    unfold FreeGroup.IsReduced
    rw [List.isChain_append]
    refine ⟨?_, by simp, ?_⟩
    · induction n with
      | zero => simp
      | succ m ih =>
        cases m with
        | zero => simp
        | succ k =>
          rw [List.replicate_succ, List.replicate_succ, List.isChain_cons_cons]
          exact ⟨by simp, by simpa [List.replicate_succ] using ih⟩
    · intro x hx y hy
      have hy' : y = (true, true) := (by simpa using hy : (true, true) = y).symm
      have hx' : x = (false, true) := List.eq_of_mem_replicate (List.mem_of_getLast? hx)
      subst hx'; subst hy'; simp
  have hmk : FreeGroup.mk (List.replicate n (false, true) ++ [(true, true)]) = aF ^ n * bF := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.toWord_of_pow false n, FreeGroup.mk_toWord]; rfl
  rw [← hmk, FreeGroup.toWord_mk, hred.reduce_eq]

private lemma zElt_mem_inter (n : ℕ) :
    zElt n ∈ cone CG (bF, 1) ∩ cone CG (bF, cE) := by
  have hdz : CG.dist 1 (zElt n) = n + 2 := by
    rw [show zElt n = ((zElt n).1, 1) from rfl, cg_dist_eq_norm_of_one_or_hasB _ _ (Or.inl rfl),
      norm_zElt]
  have hdx : CG.dist 1 (bF, (1 : C2)) = 1 := by
    rw [cg_dist_eq_norm_of_one_or_hasB _ _ (Or.inl rfl), bF, FreeGroup.norm_of]
  have hdy : CG.dist 1 (bF, cE) = 1 := by
    rw [cg_dist_eq_norm_of_one_or_hasB _ _ (Or.inr ⟨true, by simp [bF, FreeGroup.toWord_of]⟩),
      bF, FreeGroup.norm_of]
  have hanb_hasB : hasB (aF ^ n * bF) := ⟨true, by rw [toWord_anb]; simp⟩
  have hanb_norm : (aF ^ n * bF).norm = n + 1 := by
    change (aF ^ n * bF).toWord.length = n + 1
    rw [toWord_anb]; simp
  constructor
  · change CG.dist 1 (bF, 1) + CG.dist (bF, 1) (zElt n) = CG.dist 1 (zElt n)
    rw [hdx, hdz, cg_dist_eq_one]
    have heq : (bF, (1 : C2))⁻¹ * zElt n = (aF ^ n * bF, 1) := by
      simp [zElt, prod_inv_mk, Prod.mk_mul_mk, mul_assoc]
    rw [heq, cg_dist_eq_norm_of_one_or_hasB _ _ (Or.inl rfl), hanb_norm]; omega
  · change CG.dist 1 (bF, cE) + CG.dist (bF, cE) (zElt n) = CG.dist 1 (zElt n)
    rw [hdy, hdz, cg_dist_eq_one]
    have heq : (bF, cE)⁻¹ * zElt n = (aF ^ n * bF, cE) := by
      simp [zElt, prod_inv_mk, Prod.mk_mul_mk, cE_inv, mul_assoc]
    rw [heq, cg_dist_eq_norm_of_one_or_hasB _ _ (Or.inr hanb_hasB), hanb_norm]; omega

private lemma zElt_minimal (n : ℕ) (r : G0)
    (hr : r ∈ cone CG (bF, 1) ∩ cone CG (bF, cE))
    (hz : zElt n ∈ cone CG r) : r = zElt n := by
  rcases r with ⟨u, η⟩
  have hdz : CG.dist 1 (zElt n) = n + 2 := by
    rw [show zElt n = ((zElt n).1, 1) from rfl, cg_dist_eq_norm_of_one_or_hasB _ _ (Or.inl rfl),
      norm_zElt]
  have hcone : CG.dist 1 (u, η) + CG.dist (u, η) (zElt n) = n + 2 := by
    simpa [cone, hdz] using hz
  have hnorm1 : u.norm ≤ CG.dist 1 (u, η) := norm_le_cg_dist u η
  have hnorm2 : (u⁻¹ * (zElt n).1).norm ≤ CG.dist (u, η) (zElt n) := by
    rw [cg_dist_eq_one]
    exact norm_le_cg_dist _ _
  have hlcp_eq := norm_inv_mul_eq u (zElt n).1
  have hnorm_z := norm_zElt n
  have hlcp_le : lcp u.toWord (zElt n).1.toWord ≤ u.toWord.length := lcp_le_left _ _
  have htri : (zElt n).1.norm ≤ u.norm + (u⁻¹ * (zElt n).1).norm := by
    have := FreeGroup.norm_mul_le u (u⁻¹ * (zElt n).1)
    simpa using this
  have hsum_norm : u.norm + (u⁻¹ * (zElt n).1).norm = n + 2 := by omega
  have hdist1_eq : CG.dist 1 (u, η) = u.norm := by omega
  have hdist2_eq : CG.dist (u, η) (zElt n) = (u⁻¹ * (zElt n).1).norm := by omega
  have hpref : u.toWord <+: (zElt n).1.toWord := by
    rw [← lcp_eq_length_iff_prefix]
    change lcp u.toWord (zElt n).1.toWord = u.norm
    omega
  rw [toWord_zElt] at hpref
  -- Classify all prefixes of [(true, true)] ++ replicate n (false, true) ++ [(true, true)]
  by_cases hu_full : u.toWord = [(true, true)] ++ List.replicate n (false, true) ++ [(true, true)]
  · have hu_eq : u = (zElt n).1 := FreeGroup.toWord_injective (by rw [hu_full, toWord_zElt])
    subst hu_eq
    have hrem : CG.dist ((zElt n).1, η) (zElt n) = 0 := by
      rw [hdist2_eq, inv_mul_cancel, FreeGroup.norm_one]
    exact (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hrem).resolve_right
      (fun hnr => hnr (cg_connected _ _))
  · -- Proper prefix: either [] or [(true, true)] ++ replicate k (false, true) with k ≤ n
    cases hup : u.toWord with
    | nil =>
      have hu1 : u = 1 := FreeGroup.toWord_eq_nil_iff.mp hup
      subst hu1
      have hdist0 : CG.dist 1 ((1 : F2), η) = 0 := by
        rw [hdist1_eq, FreeGroup.norm_one]
      have hη1 : η = 1 := by
        have hEq := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hdist0).resolve_right
          (fun hnr => hnr (cg_connected _ _))
        exact (Prod.mk.inj hEq).2.symm
      subst hη1
      have hmemx : ((1 : F2), (1 : C2)) ∈ cone CG (bF, 1) := hr.1
      have hdx : CG.dist 1 (bF, (1 : C2)) = 1 := by
        rw [cg_dist_eq_norm_of_one_or_hasB _ _ (Or.inl rfl), bF, FreeGroup.norm_of]
      have h0 : CG.dist 1 ((1 : F2), (1 : C2)) = 0 := SimpleGraph.dist_self
      change CG.dist 1 (bF, 1) + CG.dist (bF, 1) ((1 : F2), (1 : C2)) =
        CG.dist 1 ((1 : F2), (1 : C2)) at hmemx
      omega
    | cons hd tl =>
      rw [hup] at hpref
      have hhd : hd = (true, true) := by
        rcases hpref with ⟨rest, hrest⟩
        have := congrArg List.head? hrest
        simpa using this
      subst hhd
      have htl_pref : tl <+: List.replicate n (false, true) ++ [(true, true)] := by
        rcases hpref with ⟨rest, hrest⟩
        exact ⟨rest, by simpa using hrest⟩
      have htl_lt : tl.length < n + 1 := by
        have hle := htl_pref.length_le
        have hlen : (List.replicate n (false, true) ++ [(true, true)]).length = n + 1 := by simp
        by_contra hge
        have heq_len : tl.length = (List.replicate n (false, true) ++ [(true, true)]).length := by omega
        have htl_eq := htl_pref.eq_of_length heq_len
        apply hu_full
        rw [hup, htl_eq]
        simp [List.append_assoc]
      have htl_rep : tl = List.replicate tl.length (false, true) := by
        rcases htl_pref with ⟨rest, hrest⟩
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        have hget := congrArg (fun l => l[i]?) hrest
        have hi_lt : i < n := by omega
        rw [List.getElem?_append_left hi1, List.getElem?_append_left (by simp [hi_lt])] at hget
        simp only [List.getElem?_eq_getElem hi1, List.getElem?_replicate, hi_lt, ite_true,
          Option.some.injEq] at hget
        simp [hget]
      let k := tl.length
      have hu_eq : u = bF * aF ^ k := by
        rw [← FreeGroup.mk_toWord (x := u), hup, htl_rep]
        change FreeGroup.mk ([(true, true)] ++ List.replicate k (false, true)) = bF * aF ^ k
        rw [← FreeGroup.mul_mk, ← FreeGroup.toWord_of_pow false k, FreeGroup.mk_toWord]
        rfl
      have hnotB : ¬ hasB (aF ^ k) := by
        rintro ⟨t, ht⟩
        rw [aF, FreeGroup.toWord_of_pow] at ht
        have := List.eq_of_mem_replicate ht
        simp at this
      have hu_norm : u.norm = k + 1 := by
        change u.toWord.length = k + 1
        rw [hup]; simp [k]
      have hdx : CG.dist 1 (bF, (1 : C2)) = 1 := by
        rw [cg_dist_eq_norm_of_one_or_hasB _ _ (Or.inl rfl), bF, FreeGroup.norm_of]
      have hdy : CG.dist 1 (bF, cE) = 1 := by
        rw [cg_dist_eq_norm_of_one_or_hasB _ _ (Or.inr ⟨true, by simp [bF, FreeGroup.toWord_of]⟩),
          bF, FreeGroup.norm_of]
      have hnorm_ak : (aF ^ k).norm = k := by rw [aF, FreeGroup.norm_of_pow]
      rcases c2_cases η with rfl | rfl
      · -- η = 1: contradicts (u, 1) ∈ cone (bF, cE)
        have hmemy : (u, (1 : C2)) ∈ cone CG (bF, cE) := hr.2
        change CG.dist 1 (bF, cE) + CG.dist (bF, cE) (u, 1) = CG.dist 1 (u, 1) at hmemy
        rw [hdy, hdist1_eq, hu_norm, cg_dist_eq_one] at hmemy
        have heq : (bF, cE)⁻¹ * (u, 1) = (aF ^ k, cE) := by
          rw [hu_eq]; simp [prod_inv_mk, Prod.mk_mul_mk, cE_inv]
        rw [heq] at hmemy
        have hge := norm_add_two_le_cg_dist_of_not_hasB hnotB
        rw [hnorm_ak] at hge
        omega
      · -- η = cE: contradicts (u, cE) ∈ cone (bF, 1)
        have hmemx : (u, cE) ∈ cone CG (bF, 1) := hr.1
        change CG.dist 1 (bF, 1) + CG.dist (bF, 1) (u, cE) = CG.dist 1 (u, cE) at hmemx
        rw [hdx, hdist1_eq, hu_norm, cg_dist_eq_one] at hmemx
        have heq : (bF, (1 : C2))⁻¹ * (u, cE) = (aF ^ k, cE) := by
          rw [hu_eq]; simp [prod_inv_mk, Prod.mk_mul_mk]
        rw [heq] at hmemx
        have hge := norm_add_two_le_cg_dist_of_not_hasB hnotB
        rw [hnorm_ak] at hge
        omega

private lemma zElt_injective : Function.Injective zElt := by
  intro m n h
  have := congrArg (fun g : G0 => g.1.norm) h
  rw [norm_zElt, norm_zElt] at this
  omega

end OMA.S_mo_284442

theorem OMA.solution : type_of% @OMA.S_mo_284442.main := by
  intro hall
  obtain ⟨roots, hroots⟩ := hall OMA.S_mo_284442.G0 OMA.S_mo_284442.genS
    OMA.S_mo_284442.genS_symm OMA.S_mo_284442.genS_closure OMA.S_mo_284442.cg_hyperbolic
    (OMA.S_mo_284442.bF, 1) (OMA.S_mo_284442.bF, OMA.S_mo_284442.cE)
  have hsub : ∀ n : ℕ, OMA.S_mo_284442.zElt n ∈ roots := by
    intro n
    have hmem : OMA.S_mo_284442.zElt n ∈
        ⋃ r ∈ roots, OMA.S_mo_284442.cone OMA.S_mo_284442.CG r := by
      rw [← hroots]
      exact OMA.S_mo_284442.zElt_mem_inter n
    simp only [Set.mem_iUnion] at hmem
    rcases hmem with ⟨r, hr_mem, hz_cone⟩
    have hr_inter : r ∈ OMA.S_mo_284442.cone OMA.S_mo_284442.CG (OMA.S_mo_284442.bF, 1) ∩
        OMA.S_mo_284442.cone OMA.S_mo_284442.CG (OMA.S_mo_284442.bF, OMA.S_mo_284442.cE) := by
      rw [hroots]
      refine Set.mem_iUnion₂.mpr ⟨r, hr_mem, ?_⟩
      simp [OMA.S_mo_284442.cone]
    have heq := OMA.S_mo_284442.zElt_minimal n r hr_inter hz_cone
    rwa [← heq]
  have hinf : Set.Infinite (Set.range OMA.S_mo_284442.zElt) :=
    Set.infinite_range_of_injective OMA.S_mo_284442.zElt_injective
  have hfin : (Set.range OMA.S_mo_284442.zElt).Finite :=
    roots.finite_toSet.subset (by rintro _ ⟨n, rfl⟩; exact hsub n)
  exact hinf hfin
