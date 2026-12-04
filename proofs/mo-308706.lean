import OMAStatements.S_mo_308706
import Mathlib.Data.Fintype.Perm

open OMA.S_mo_308706

private abbrev P := Equiv.Perm (Fin 4)
private abbrev a : P := Equiv.swap 0 1
private abbrev b : P := Equiv.swap 0 2
private abbrev x : P := a * Equiv.swap 2 3
private abbrev y : P := b * Equiv.swap 1 3

local instance : Fintype P := fintypePerm

set_option maxHeartbeats 1000000 in
private theorem centralizerX : ∀ t : P, x * t = t * x → t ^ 4 = 1 := by
  decide

set_option maxHeartbeats 1000000 in
private theorem centralizerY : ∀ t : P, y * t = t * y → t ^ 4 = 1 := by
  decide

private theorem inCentralizer {g c : P} (h : c * g = g * c) :
    g ∈ Subgroup.centralizer ({c} : Set P) := by
  simpa only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq] using h

private theorem inNil (g c : P) (hx : c * x = x * c) (hg : c * g = g * c)
    (hc : ∀ t : P, c * t = t * c → t ^ 4 = 1) : g ∈ nilpotentizer x := by
  let K := Subgroup.closure ({x, g} : Set P)
  have hK : K ≤ Subgroup.centralizer ({c} : Set P) := by
    exact (Subgroup.closure_le _).mpr (Set.pair_subset (inCentralizer hx) (inCentralizer hg))
  have hp : IsPGroup 2 K := by
    apply isPGroup_iff_pow_pow_eq_one.mpr
    intro t
    refine ⟨2, Subtype.ext ?_⟩
    exact hc t (Subgroup.mem_centralizer_iff.mp (hK t.property) c rfl)
  exact hp.isNilpotent

private theorem trivialCentralizer :
    ∀ z : P, x * z = z * x → (a * b) * z = z * (a * b) → z = 1 := by
  decide

private theorem productOutside : a * b ∉ nilpotentizer x := by
  let K := Subgroup.closure ({x, a * b} : Set P)
  intro hn
  let _ : Group.IsNilpotent K := hn
  let u : K := ⟨x, Subgroup.subset_closure (by simp)⟩
  let v : K := ⟨a * b, Subgroup.subset_closure (by simp)⟩
  have hne : x ≠ 1 := by decide
  let _ : Nontrivial K := nontrivial_of_ne u 1 (fun h => hne (congrArg Subtype.val h))
  apply Group.IsNilpotent.center_ne_bot (G := K)
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro z hz
  apply Subtype.ext
  exact trivialCentralizer z (congrArg Subtype.val (Subgroup.mem_center_iff.mp hz u))
    (congrArg Subtype.val (Subgroup.mem_center_iff.mp hz v))

theorem OMA.solution : type_of% @OMA.S_mo_308706.main := by
  rintro ⟨H, hH⟩
  have memH (g : P) : g ∈ H ↔ g ∈ nilpotentizer x := by
    change g ∈ (H : Set P) ↔ _
    rw [hH]
  have ha : a ∈ H := by
    apply (memH a).mpr
    exact inNil a x rfl (by decide) centralizerX
  have hb : b ∈ H := by
    apply (memH b).mpr
    exact inNil b y (by decide) (by decide) centralizerY
  exact productOutside ((memH _).mp (H.mul_mem ha hb))
