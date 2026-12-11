import OMAStatements.S_mo_90058
import Mathlib

namespace OMA.R_mo_90058_R1

/-- Simplicity follows if every pair in a stage has a suitable later-stage
normal generation certificate. -/
private theorem simpleOfExhaustion {G : Type} [Group G] [Infinite G]
    (K : ℕ → Subgroup G) (hmono : Monotone K) (hcover : ∀ g : G, ∃ i, g ∈ K i)
    (hstep : ∀ (i : ℕ) (x y : K i), x ≠ 1 → ∃ (j : ℕ) (hij : i ≤ j),
      Subgroup.inclusion (hmono hij) y ∈
        Subgroup.normalClosure ({Subgroup.inclusion (hmono hij) x} : Set (K j))) :
    IsSimpleGroup G := by
  refine { toNontrivial := inferInstance, eq_bot_or_eq_top_of_normal := fun N hN => ?_ }
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  right
  rw [Subgroup.eq_top_iff']
  intro y
  have hnon : ∃ x : G, x ∈ N ∧ x ≠ 1 := by
    by_contra! h
    exact hbot ((Subgroup.eq_bot_iff_forall N).mpr h)
  obtain ⟨x, hxN, hx⟩ := hnon
  obtain ⟨i, hxi⟩ := hcover x
  obtain ⟨j, hyj⟩ := hcover y
  let k := max i j
  let xk : K k := ⟨x, hmono (le_max_left i j) hxi⟩
  let yk : K k := ⟨y, hmono (le_max_right i j) hyj⟩
  have hxk : xk ≠ 1 := fun h => hx (congrArg Subtype.val h)
  obtain ⟨l, hkl, hycl⟩ := hstep k xk yk hxk
  let : N.Normal := hN
  have hle : Subgroup.normalClosure
      ({Subgroup.inclusion (hmono hkl) xk} : Set (K l)) ≤ N.comap (K l).subtype := by
    apply Subgroup.normalClosure_le_normal
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact hxN
  exact hle hycl

/-- An infinite simple group cannot have a finite quotient separating a
nonidentity element. -/
private theorem notResiduallyFinite {G : Type} [Group G] [Infinite G] [IsSimpleGroup G] :
    ¬ Group.ResiduallyFinite G := by
  intro hrf
  let : Group.ResiduallyFinite G := hrf
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨N, hgN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem g hg
  have hbot : N.toSubgroup = ⊥ := by
    rcases (show N.toSubgroup.Normal from inferInstance).eq_bot_or_eq_top with h | h
    · exact h
    · exact (hgN (show g ∈ N.toSubgroup from h.symm ▸ Subgroup.mem_top g)).elim
  have hfinite : Finite (G ⧸ N.toSubgroup) := inferInstance
  rw [hbot] at hfinite
  have hfinG : Finite G := Finite.of_equiv _ QuotientGroup.quotientBot.toEquiv
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite G)) hfinG

/-- A discrete subgroup admits an exhaustion whose finite stages certify
normal generation of every pair. -/
def H1 : Prop :=
  ∃ (n : ℕ) (G : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℝ)),
    3 ≤ n ∧ DiscreteTopology G ∧ Infinite G ∧
    ∃ (K : ℕ → Subgroup G) (hmono : Monotone K), (∀ i, (K i).FG) ∧
      (∀ g : G, ∃ i, g ∈ K i) ∧
      ∀ (i : ℕ) (x y : K i), x ≠ 1 → ∃ (j : ℕ) (hij : i ≤ j),
        Subgroup.inclusion (hmono hij) y ∈
          Subgroup.normalClosure ({Subgroup.inclusion (hmono hij) x} : Set (K j))

/-- Malcev's theorem for finitely generated real special linear subgroups. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℝ)),
    Group.FG G → Group.ResiduallyFinite G

theorem main : H1 → H2 → type_of% @OMA.S_mo_90058.main := by
  intro h₁ h₂
  obtain ⟨n, G, hn, hd, hi, K, hm, _, hc, hs⟩ := h₁
  let : Infinite G := hi
  let hsimple : IsSimpleGroup G := simpleOfExhaustion K hm hc hs
  exact ⟨n, G, hn, hd, hsimple, fun hfg => notResiduallyFinite (h₂ n G hfg)⟩

end OMA.R_mo_90058_R1
