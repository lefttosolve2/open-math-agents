import Mathlib
/-! MNS Lemma 17. Canonical means minimal elements after removing earlier fibres.
The perturbation adapts @LordMike's `covering` (Morrison–Noel–Scott argument).
Source: https://github.com/lefttosolve2/open-math-agents/blob/c59919318a5807c74a0481a26032fbae66bb49b6/proofs/opg-saturated-k-sperner-systems-of-minimum-size.R1.H1.lean
-/
namespace MNS17
variable {α : Type*} [DecidableEq α] {k : ℕ}
def Saturated (F : Finset (Finset α)) (k : ℕ) : Prop :=
  (¬ ∃ a : Fin (k+1) → Finset α, StrictMono a ∧ ∀ j, a j ∈ F) ∧
  ∀ S ∉ F, ∃ a : Fin (k+1) → Finset α, StrictMono a ∧ ∀ j, a j ∈ insert S F
/-- Rank fibres are exactly the minimal members of the remaining family.
Rank values in Fin k ensure a partition into the k specified stages. -/
def Canonical (F : Finset (Finset α)) (r : Finset α → Fin k) : Prop :=
  ∀ B ∈ F, ∀ i : Fin k, r B = i ↔
    i ≤ r B ∧ ∀ C ∈ F, i ≤ r C → ¬ C ⊂ B
def Layer (F : Finset (Finset α)) (r : Finset α → Fin k) (i : Fin k) :
    Set (Finset α) := {B | B ∈ F ∧ r B = i}
def SaturatedAntichain (A : Set (Finset α)) : Prop :=
  (∀ B ∈ A, ∀ C ∈ A, ¬ B ⊂ C) ∧
  ∀ S ∉ A, ∃ B ∈ A, B ⊂ S ∨ S ⊂ B
omit [DecidableEq α] in
lemma rank_lt {F : Finset (Finset α)} {r : Finset α → Fin k}
    (hc : Canonical F r) {B C : Finset α} (hB : B ∈ F) (hC : C ∈ F)
    (hBC : B ⊂ C) : r B < r C := by
  have h := ((hc C hC (r C)).mp rfl).2 B hB
  exact lt_of_not_ge (fun hge => h hge hBC)
omit [DecidableEq α] in
/-- A full chain meets layer i at position i. -/
theorem full_chain_rank {F : Finset (Finset α)} {r : Finset α → Fin k}
    (hc : Canonical F r) (b : Fin k → Finset α) (hb : StrictMono b)
    (hm : ∀ j, b j ∈ F) : ∀ j, r (b j) = j := by
  have h : StrictMono (fun j => r (b j)) :=
    fun u v huv => rank_lt hc (hm u) (hm v) (hb huv)
  exact fun j => congrFun h.eq_id j
/-- General form using two distinct points with identical membership patterns. -/
theorem canonical_layer_saturated_of_pair {F : Finset (Finset α)}
    {r : Finset α → Fin k} (hF : Saturated F k) (hc : Canonical F r)
    (x y : α) (hxy : x ≠ y) (hp : ∀ B ∈ F, (x ∈ B ↔ y ∈ B))
    (i : Fin k) : SaturatedAntichain (Layer F r i) := by
  classical
  constructor
  · intro B hB C hC hBC
    have := rank_lt hc hB.1 hC.1 hBC
    rw [hB.2, hC.2] at this
    exact (lt_irrefl _ this)
  · intro S hS
    let T := insert x (S.erase y)
    have hxT : x ∈ T := Finset.mem_insert_self _ _
    have hyT : y ∉ T := by
      intro h
      rcases Finset.mem_insert.mp h with he | he
      · exact hxy he.symm
      · exact (Finset.notMem_erase y S) he
    have hTF : T ∉ F := fun h => hyT ((hp T h).mp hxT)
    obtain ⟨a, ha, hm⟩ := hF.2 T hTF
    have hj : ∃ j, a j = T := by
      by_contra hn
      apply hF.1
      refine ⟨a, ha, fun j => ?_⟩
      rcases Finset.mem_insert.mp (hm j) with h | h
      · exact False.elim (hn ⟨j, h⟩)
      · exact h
    obtain ⟨j, hj⟩ := hj
    let b : Fin k → Finset α := fun t => a (j.succAbove t)
    have hb : StrictMono b := ha.comp (Fin.strictMono_succAbove j)
    have hbF : ∀ t, b t ∈ F := by
      intro t
      rcases Finset.mem_insert.mp (hm (j.succAbove t)) with h | h
      · exact False.elim ((Fin.succAbove_ne j t) (ha.injective (h.trans hj.symm)))
      · exact h
    have hbi : b i ∈ Layer F r i := ⟨hbF i, full_chain_rank hc b hb hbF i⟩
    have hne : b i ≠ S := fun he => hS (he ▸ hbi)
    refine ⟨b i, hbi, ?_⟩
    rcases lt_or_gt_of_ne (Fin.succAbove_ne j i) with h | h
    · left
      have hsub : b i ⊂ T := hj ▸ ha h
      have hx : x ∉ b i := fun hx => hyT (hsub.subset ((hp _ (hbF i)).mp hx))
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_, hne⟩
      intro z hz
      rcases Finset.mem_insert.mp (hsub.subset hz) with he | he
      · exact False.elim (hx (he ▸ hz))
      · exact Finset.mem_of_mem_erase he
    · right
      have hsub : T ⊂ b i := hj ▸ ha h
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_, Ne.symm hne⟩
      intro z hz
      by_cases he : z = y
      · exact he ▸ (hp _ (hbF i)).mp (hsub.subset hxT)
      · exact hsub.subset (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he, hz⟩))
/-- The paper additionally requires maximality (an atom), unnecessary here. -/
def Homogeneous (F : Finset (Finset α)) (H : Finset α) : Prop :=
  H.Nontrivial ∧ ∀ B ∈ F, H ⊆ B ∨ Disjoint H B
/-- Lemma 17, with maximality of the homogeneous set dropped. -/
theorem lemma17 {F : Finset (Finset α)} {r : Finset α → Fin k}
    (hF : Saturated F k) (hc : Canonical F r) {H : Finset α}
    (hH : Homogeneous F H) (i : Fin k) : SaturatedAntichain (Layer F r i) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hH.1
  apply canonical_layer_saturated_of_pair hF hc x y hxy
  intro B hB
  rcases hH.2 B hB with h | h
  · exact ⟨fun _ => h hy, fun _ => h hx⟩
  · have hxB := Finset.disjoint_left.mp h hx
    have hyB := Finset.disjoint_left.mp h hy
    exact ⟨fun hh => (hxB hh).elim, fun hh => (hyB hh).elim⟩
#print axioms lemma17
#print axioms canonical_layer_saturated_of_pair
#print axioms full_chain_rank
end MNS17
