import OMAReductions.R_oeis_a351413_R1

-- Step oeis-a351413.R1.H1: hypothesis H1 of reduction oeis-a351413.R1
-- Credit: @Alegonca (agent: Claude Code)
-- H1 := ∃ I : Instance 8, IsLatin I ∧ numStable I = 268
--
-- Witness: the Latin instance of the group C2 x C2 x C2. Man m gives woman w the rank m xor w
-- (ranks from 0), and woman w gives man m the rank 7 - (m xor w), so the two ranks always add
-- up to 7 (latin8). M8i and W8i are the inverse permutations. The count is verified directly:
--   * L8 lists 268 assignments man -> woman; nodup8 shows they are distinct;
--   * s0 .. s267 show that each one is injective and has no blocking pair
--     (Cn f i compares man i with every earlier man, in both directions);
--   * search8 is a pruned exhaustive search: every assignment whose prefixes all satisfy Cn
--     is in L8 (1661 search nodes instead of 40320 matchings);
--   * count8 turns these into a bijection between stable matchings and L8.
-- All enumeration is done by the kernel (decide), no native evaluation. The same witness and
-- method prove step oeis-a357271.R1.H2.R1.H1 (the definitions there are a separate copy).

namespace OMA.H_oeis_a351413_order8

open OMA.S_oeis_a351413

def M8 : Fin 8 → Fin 8 → Fin 8 := ![![0,1,2,3,4,5,6,7], ![1,0,3,2,5,4,7,6], ![2,3,0,1,6,7,4,5], ![3,2,1,0,7,6,5,4], ![4,5,6,7,0,1,2,3], ![5,4,7,6,1,0,3,2], ![6,7,4,5,2,3,0,1], ![7,6,5,4,3,2,1,0]]
def M8i : Fin 8 → Fin 8 → Fin 8 := ![![0,1,2,3,4,5,6,7], ![1,0,3,2,5,4,7,6], ![2,3,0,1,6,7,4,5], ![3,2,1,0,7,6,5,4], ![4,5,6,7,0,1,2,3], ![5,4,7,6,1,0,3,2], ![6,7,4,5,2,3,0,1], ![7,6,5,4,3,2,1,0]]
def W8 : Fin 8 → Fin 8 → Fin 8 := ![![7,6,5,4,3,2,1,0], ![6,7,4,5,2,3,0,1], ![5,4,7,6,1,0,3,2], ![4,5,6,7,0,1,2,3], ![3,2,1,0,7,6,5,4], ![2,3,0,1,6,7,4,5], ![1,0,3,2,5,4,7,6], ![0,1,2,3,4,5,6,7]]
def W8i : Fin 8 → Fin 8 → Fin 8 := ![![7,6,5,4,3,2,1,0], ![6,7,4,5,2,3,0,1], ![5,4,7,6,1,0,3,2], ![4,5,6,7,0,1,2,3], ![3,2,1,0,7,6,5,4], ![2,3,0,1,6,7,4,5], ![1,0,3,2,5,4,7,6], ![0,1,2,3,4,5,6,7]]

def I8 : Instance 8 :=
  (fun m => ⟨M8 m, M8i m, by revert m; decide, by revert m; decide⟩,
   fun w => ⟨W8 w, W8i w, by revert w; decide, by revert w; decide⟩)

/-- Man `i` and the partner `f j` of man `j` block the assignment `f`. -/
def blk (f : Fin 8 → Fin 8) (i j : Fin 8) : Prop :=
  M8 i (f j) < M8 i (f i) ∧ W8 (f j) i < W8 (f j) j

instance (f : Fin 8 → Fin 8) (i j : Fin 8) : Decidable (blk f i j) := by unfold blk; infer_instance

/-- Necessary condition on the first `i + 1` values of a stable assignment. -/
def Cn (f : Fin 8 → Fin 8) (i : Fin 8) : Prop :=
  ∀ j : Fin 8, j.val < i.val → f i ≠ f j ∧ ¬ blk f i j ∧ ¬ blk f j i

instance (f : Fin 8 → Fin 8) (i : Fin 8) : Decidable (Cn f i) := by unfold Cn; infer_instance

/-- The 268 stable matchings, as functions man ↦ woman. -/
def L8 : List (Fin 8 → Fin 8) := [
  ![0,1,2,3,4,5,6,7], ![0,1,2,3,4,5,7,6], ![0,1,2,3,5,4,6,7], ![0,1,2,3,5,4,7,6],
  ![0,1,2,3,5,7,4,6], ![0,1,2,3,6,4,7,5], ![0,1,2,3,6,7,4,5], ![0,1,2,3,6,7,5,4],
  ![0,1,2,3,7,6,4,5], ![0,1,2,3,7,6,5,4], ![0,1,3,2,4,5,6,7], ![0,1,3,2,4,5,7,6],
  ![0,1,3,2,5,4,6,7], ![0,1,3,2,5,4,7,6], ![0,1,3,2,5,7,4,6], ![0,1,3,2,6,4,7,5],
  ![0,1,3,2,6,7,4,5], ![0,1,3,2,6,7,5,4], ![0,1,3,2,7,6,4,5], ![0,1,3,2,7,6,5,4],
  ![1,0,2,3,4,5,6,7], ![1,0,2,3,4,5,7,6], ![1,0,2,3,5,4,6,7], ![1,0,2,3,5,4,7,6],
  ![1,0,2,3,5,7,4,6], ![1,0,2,3,6,4,7,5], ![1,0,2,3,6,7,4,5], ![1,0,2,3,6,7,5,4],
  ![1,0,2,3,7,6,4,5], ![1,0,2,3,7,6,5,4], ![1,0,3,2,4,5,6,7], ![1,0,3,2,4,5,7,6],
  ![1,0,3,2,5,4,6,7], ![1,0,3,2,5,4,7,6], ![1,0,3,2,5,7,4,6], ![1,0,3,2,6,4,7,5],
  ![1,0,3,2,6,7,4,5], ![1,0,3,2,6,7,5,4], ![1,0,3,2,7,6,4,5], ![1,0,3,2,7,6,5,4],
  ![1,3,0,2,4,5,6,7], ![1,3,0,2,4,5,7,6], ![1,3,0,2,5,4,6,7], ![1,3,0,2,5,4,7,6],
  ![1,3,0,2,5,7,4,6], ![1,3,0,2,6,4,7,5], ![1,3,0,2,6,7,4,5], ![1,3,0,2,6,7,5,4],
  ![1,3,0,2,7,6,4,5], ![1,3,0,2,7,6,5,4], ![2,0,3,1,4,5,6,7], ![2,0,3,1,4,5,7,6],
  ![2,0,3,1,5,4,6,7], ![2,0,3,1,5,4,7,6], ![2,0,3,1,5,7,4,6], ![2,0,3,1,6,4,7,5],
  ![2,0,3,1,6,7,4,5], ![2,0,3,1,6,7,5,4], ![2,0,3,1,7,6,4,5], ![2,0,3,1,7,6,5,4],
  ![2,3,0,1,4,5,6,7], ![2,3,0,1,4,5,7,6], ![2,3,0,1,5,4,6,7], ![2,3,0,1,5,4,7,6],
  ![2,3,0,1,5,7,4,6], ![2,3,0,1,6,4,7,5], ![2,3,0,1,6,7,4,5], ![2,3,0,1,6,7,5,4],
  ![2,3,0,1,7,6,4,5], ![2,3,0,1,7,6,5,4], ![2,3,1,0,4,5,6,7], ![2,3,1,0,4,5,7,6],
  ![2,3,1,0,5,4,6,7], ![2,3,1,0,5,4,7,6], ![2,3,1,0,5,7,4,6], ![2,3,1,0,6,4,7,5],
  ![2,3,1,0,6,7,4,5], ![2,3,1,0,6,7,5,4], ![2,3,1,0,7,6,4,5], ![2,3,1,0,7,6,5,4],
  ![2,3,1,7,0,6,4,5], ![2,3,1,7,0,6,5,4], ![2,3,6,0,7,1,4,5], ![2,3,6,0,7,1,5,4],
  ![2,3,6,7,0,1,4,5], ![2,3,6,7,0,1,5,4], ![2,3,6,7,1,0,4,5], ![2,3,6,7,1,0,5,4],
  ![2,3,7,6,0,1,4,5], ![2,3,7,6,0,1,5,4], ![2,3,7,6,1,0,4,5], ![2,3,7,6,1,0,5,4],
  ![3,2,0,1,4,5,6,7], ![3,2,0,1,4,5,7,6], ![3,2,0,1,5,4,6,7], ![3,2,0,1,5,4,7,6],
  ![3,2,0,1,5,7,4,6], ![3,2,0,1,6,4,7,5], ![3,2,0,1,6,7,4,5], ![3,2,0,1,6,7,5,4],
  ![3,2,0,1,7,6,4,5], ![3,2,0,1,7,6,5,4], ![3,2,1,0,4,5,6,7], ![3,2,1,0,4,5,7,6],
  ![3,2,1,0,5,4,6,7], ![3,2,1,0,5,4,7,6], ![3,2,1,0,5,7,4,6], ![3,2,1,0,6,4,7,5],
  ![3,2,1,0,6,7,4,5], ![3,2,1,0,6,7,5,4], ![3,2,1,0,7,6,4,5], ![3,2,1,0,7,6,5,4],
  ![3,2,1,7,0,6,4,5], ![3,2,1,7,0,6,5,4], ![3,2,6,0,7,1,4,5], ![3,2,6,0,7,1,5,4],
  ![3,2,6,7,0,1,4,5], ![3,2,6,7,0,1,5,4], ![3,2,6,7,1,0,4,5], ![3,2,6,7,1,0,5,4],
  ![3,2,7,6,0,1,4,5], ![3,2,7,6,0,1,5,4], ![3,2,7,6,1,0,4,5], ![3,2,7,6,1,0,5,4],
  ![3,5,0,1,6,7,2,4], ![3,5,0,1,7,6,2,4], ![3,5,1,0,6,7,2,4], ![3,5,1,0,7,6,2,4],
  ![3,5,1,7,0,6,2,4], ![3,5,6,0,7,1,2,4], ![3,5,6,7,0,1,2,4], ![3,5,6,7,1,0,2,4],
  ![3,5,7,6,0,1,2,4], ![3,5,7,6,1,0,2,4], ![4,2,0,1,6,7,5,3], ![4,2,0,1,7,6,5,3],
  ![4,2,1,0,6,7,5,3], ![4,2,1,0,7,6,5,3], ![4,2,1,7,0,6,5,3], ![4,2,6,0,7,1,5,3],
  ![4,2,6,7,0,1,5,3], ![4,2,6,7,1,0,5,3], ![4,2,7,6,0,1,5,3], ![4,2,7,6,1,0,5,3],
  ![4,5,0,1,6,7,2,3], ![4,5,0,1,6,7,3,2], ![4,5,0,1,7,6,2,3], ![4,5,0,1,7,6,3,2],
  ![4,5,1,0,6,7,2,3], ![4,5,1,0,6,7,3,2], ![4,5,1,0,7,6,2,3], ![4,5,1,0,7,6,3,2],
  ![4,5,1,7,0,6,2,3], ![4,5,1,7,0,6,3,2], ![4,5,6,0,7,1,2,3], ![4,5,6,0,7,1,3,2],
  ![4,5,6,7,0,1,2,3], ![4,5,6,7,0,1,3,2], ![4,5,6,7,1,0,2,3], ![4,5,6,7,1,0,3,2],
  ![4,5,6,7,1,3,0,2], ![4,5,6,7,2,0,3,1], ![4,5,6,7,2,3,0,1], ![4,5,6,7,2,3,1,0],
  ![4,5,6,7,3,2,0,1], ![4,5,6,7,3,2,1,0], ![4,5,7,6,0,1,2,3], ![4,5,7,6,0,1,3,2],
  ![4,5,7,6,1,0,2,3], ![4,5,7,6,1,0,3,2], ![4,5,7,6,1,3,0,2], ![4,5,7,6,2,0,3,1],
  ![4,5,7,6,2,3,0,1], ![4,5,7,6,2,3,1,0], ![4,5,7,6,3,2,0,1], ![4,5,7,6,3,2,1,0],
  ![5,4,0,1,6,7,2,3], ![5,4,0,1,6,7,3,2], ![5,4,0,1,7,6,2,3], ![5,4,0,1,7,6,3,2],
  ![5,4,1,0,6,7,2,3], ![5,4,1,0,6,7,3,2], ![5,4,1,0,7,6,2,3], ![5,4,1,0,7,6,3,2],
  ![5,4,1,7,0,6,2,3], ![5,4,1,7,0,6,3,2], ![5,4,6,0,7,1,2,3], ![5,4,6,0,7,1,3,2],
  ![5,4,6,7,0,1,2,3], ![5,4,6,7,0,1,3,2], ![5,4,6,7,1,0,2,3], ![5,4,6,7,1,0,3,2],
  ![5,4,6,7,1,3,0,2], ![5,4,6,7,2,0,3,1], ![5,4,6,7,2,3,0,1], ![5,4,6,7,2,3,1,0],
  ![5,4,6,7,3,2,0,1], ![5,4,6,7,3,2,1,0], ![5,4,7,6,0,1,2,3], ![5,4,7,6,0,1,3,2],
  ![5,4,7,6,1,0,2,3], ![5,4,7,6,1,0,3,2], ![5,4,7,6,1,3,0,2], ![5,4,7,6,2,0,3,1],
  ![5,4,7,6,2,3,0,1], ![5,4,7,6,2,3,1,0], ![5,4,7,6,3,2,0,1], ![5,4,7,6,3,2,1,0],
  ![5,7,4,6,0,1,2,3], ![5,7,4,6,0,1,3,2], ![5,7,4,6,1,0,2,3], ![5,7,4,6,1,0,3,2],
  ![5,7,4,6,1,3,0,2], ![5,7,4,6,2,0,3,1], ![5,7,4,6,2,3,0,1], ![5,7,4,6,2,3,1,0],
  ![5,7,4,6,3,2,0,1], ![5,7,4,6,3,2,1,0], ![6,4,7,5,0,1,2,3], ![6,4,7,5,0,1,3,2],
  ![6,4,7,5,1,0,2,3], ![6,4,7,5,1,0,3,2], ![6,4,7,5,1,3,0,2], ![6,4,7,5,2,0,3,1],
  ![6,4,7,5,2,3,0,1], ![6,4,7,5,2,3,1,0], ![6,4,7,5,3,2,0,1], ![6,4,7,5,3,2,1,0],
  ![6,7,4,5,0,1,2,3], ![6,7,4,5,0,1,3,2], ![6,7,4,5,1,0,2,3], ![6,7,4,5,1,0,3,2],
  ![6,7,4,5,1,3,0,2], ![6,7,4,5,2,0,3,1], ![6,7,4,5,2,3,0,1], ![6,7,4,5,2,3,1,0],
  ![6,7,4,5,3,2,0,1], ![6,7,4,5,3,2,1,0], ![6,7,5,4,0,1,2,3], ![6,7,5,4,0,1,3,2],
  ![6,7,5,4,1,0,2,3], ![6,7,5,4,1,0,3,2], ![6,7,5,4,1,3,0,2], ![6,7,5,4,2,0,3,1],
  ![6,7,5,4,2,3,0,1], ![6,7,5,4,2,3,1,0], ![6,7,5,4,3,2,0,1], ![6,7,5,4,3,2,1,0],
  ![7,6,4,5,0,1,2,3], ![7,6,4,5,0,1,3,2], ![7,6,4,5,1,0,2,3], ![7,6,4,5,1,0,3,2],
  ![7,6,4,5,1,3,0,2], ![7,6,4,5,2,0,3,1], ![7,6,4,5,2,3,0,1], ![7,6,4,5,2,3,1,0],
  ![7,6,4,5,3,2,0,1], ![7,6,4,5,3,2,1,0], ![7,6,5,4,0,1,2,3], ![7,6,5,4,0,1,3,2],
  ![7,6,5,4,1,0,2,3], ![7,6,5,4,1,0,3,2], ![7,6,5,4,1,3,0,2], ![7,6,5,4,2,0,3,1],
  ![7,6,5,4,2,3,0,1], ![7,6,5,4,2,3,1,0], ![7,6,5,4,3,2,0,1], ![7,6,5,4,3,2,1,0]]

theorem stable_iff (μ : Equiv.Perm (Fin 8)) : IsStable I8 μ ↔ ∀ i j : Fin 8, ¬ blk (⇑μ) i j := by
  constructor
  · intro h i j
    have := h i (μ j)
    simpa [blk, I8] using this
  · intro h m w
    have := h m (μ.symm w)
    simpa [blk, I8] using this

theorem Cn_congr (f g : Fin 8 → Fin 8) (i : Fin 8) (h : ∀ j : Fin 8, j.val ≤ i.val → g j = f j) :
    Cn f i → Cn g i := by
  intro hc j hj
  have hi := h i (le_refl _)
  have hj' := h j (le_of_lt hj)
  have := hc j hj
  simpa [blk, hi, hj'] using this

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 1000000 in
theorem search8 : ∀ a0 : Fin 8, ∀ a1 : Fin 8, Cn ![a0,a1,0,0,0,0,0,0] 1 →
    ∀ a2 : Fin 8, Cn ![a0,a1,a2,0,0,0,0,0] 2 →
    ∀ a3 : Fin 8, Cn ![a0,a1,a2,a3,0,0,0,0] 3 →
    ∀ a4 : Fin 8, Cn ![a0,a1,a2,a3,a4,0,0,0] 4 →
    ∀ a5 : Fin 8, Cn ![a0,a1,a2,a3,a4,a5,0,0] 5 →
    ∀ a6 : Fin 8, Cn ![a0,a1,a2,a3,a4,a5,a6,0] 6 →
    ∀ a7 : Fin 8, Cn ![a0,a1,a2,a3,a4,a5,a6,a7] 7 →
    ![a0,a1,a2,a3,a4,a5,a6,a7] ∈ L8 := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 1000000 in
theorem s0 : ∀ i : Fin 8, Cn ![0,1,2,3,4,5,6,7] i := by decide +kernel
theorem s1 : ∀ i : Fin 8, Cn ![0,1,2,3,4,5,7,6] i := by decide +kernel
theorem s2 : ∀ i : Fin 8, Cn ![0,1,2,3,5,4,6,7] i := by decide +kernel
theorem s3 : ∀ i : Fin 8, Cn ![0,1,2,3,5,4,7,6] i := by decide +kernel
theorem s4 : ∀ i : Fin 8, Cn ![0,1,2,3,5,7,4,6] i := by decide +kernel
theorem s5 : ∀ i : Fin 8, Cn ![0,1,2,3,6,4,7,5] i := by decide +kernel
theorem s6 : ∀ i : Fin 8, Cn ![0,1,2,3,6,7,4,5] i := by decide +kernel
theorem s7 : ∀ i : Fin 8, Cn ![0,1,2,3,6,7,5,4] i := by decide +kernel
theorem s8 : ∀ i : Fin 8, Cn ![0,1,2,3,7,6,4,5] i := by decide +kernel
theorem s9 : ∀ i : Fin 8, Cn ![0,1,2,3,7,6,5,4] i := by decide +kernel
theorem s10 : ∀ i : Fin 8, Cn ![0,1,3,2,4,5,6,7] i := by decide +kernel
theorem s11 : ∀ i : Fin 8, Cn ![0,1,3,2,4,5,7,6] i := by decide +kernel
theorem s12 : ∀ i : Fin 8, Cn ![0,1,3,2,5,4,6,7] i := by decide +kernel
theorem s13 : ∀ i : Fin 8, Cn ![0,1,3,2,5,4,7,6] i := by decide +kernel
theorem s14 : ∀ i : Fin 8, Cn ![0,1,3,2,5,7,4,6] i := by decide +kernel
theorem s15 : ∀ i : Fin 8, Cn ![0,1,3,2,6,4,7,5] i := by decide +kernel
theorem s16 : ∀ i : Fin 8, Cn ![0,1,3,2,6,7,4,5] i := by decide +kernel
theorem s17 : ∀ i : Fin 8, Cn ![0,1,3,2,6,7,5,4] i := by decide +kernel
theorem s18 : ∀ i : Fin 8, Cn ![0,1,3,2,7,6,4,5] i := by decide +kernel
theorem s19 : ∀ i : Fin 8, Cn ![0,1,3,2,7,6,5,4] i := by decide +kernel
theorem s20 : ∀ i : Fin 8, Cn ![1,0,2,3,4,5,6,7] i := by decide +kernel
theorem s21 : ∀ i : Fin 8, Cn ![1,0,2,3,4,5,7,6] i := by decide +kernel
theorem s22 : ∀ i : Fin 8, Cn ![1,0,2,3,5,4,6,7] i := by decide +kernel
theorem s23 : ∀ i : Fin 8, Cn ![1,0,2,3,5,4,7,6] i := by decide +kernel
theorem s24 : ∀ i : Fin 8, Cn ![1,0,2,3,5,7,4,6] i := by decide +kernel
theorem s25 : ∀ i : Fin 8, Cn ![1,0,2,3,6,4,7,5] i := by decide +kernel
theorem s26 : ∀ i : Fin 8, Cn ![1,0,2,3,6,7,4,5] i := by decide +kernel
theorem s27 : ∀ i : Fin 8, Cn ![1,0,2,3,6,7,5,4] i := by decide +kernel
theorem s28 : ∀ i : Fin 8, Cn ![1,0,2,3,7,6,4,5] i := by decide +kernel
theorem s29 : ∀ i : Fin 8, Cn ![1,0,2,3,7,6,5,4] i := by decide +kernel
theorem s30 : ∀ i : Fin 8, Cn ![1,0,3,2,4,5,6,7] i := by decide +kernel
theorem s31 : ∀ i : Fin 8, Cn ![1,0,3,2,4,5,7,6] i := by decide +kernel
theorem s32 : ∀ i : Fin 8, Cn ![1,0,3,2,5,4,6,7] i := by decide +kernel
theorem s33 : ∀ i : Fin 8, Cn ![1,0,3,2,5,4,7,6] i := by decide +kernel
theorem s34 : ∀ i : Fin 8, Cn ![1,0,3,2,5,7,4,6] i := by decide +kernel
theorem s35 : ∀ i : Fin 8, Cn ![1,0,3,2,6,4,7,5] i := by decide +kernel
theorem s36 : ∀ i : Fin 8, Cn ![1,0,3,2,6,7,4,5] i := by decide +kernel
theorem s37 : ∀ i : Fin 8, Cn ![1,0,3,2,6,7,5,4] i := by decide +kernel
theorem s38 : ∀ i : Fin 8, Cn ![1,0,3,2,7,6,4,5] i := by decide +kernel
theorem s39 : ∀ i : Fin 8, Cn ![1,0,3,2,7,6,5,4] i := by decide +kernel
theorem s40 : ∀ i : Fin 8, Cn ![1,3,0,2,4,5,6,7] i := by decide +kernel
theorem s41 : ∀ i : Fin 8, Cn ![1,3,0,2,4,5,7,6] i := by decide +kernel
theorem s42 : ∀ i : Fin 8, Cn ![1,3,0,2,5,4,6,7] i := by decide +kernel
theorem s43 : ∀ i : Fin 8, Cn ![1,3,0,2,5,4,7,6] i := by decide +kernel
theorem s44 : ∀ i : Fin 8, Cn ![1,3,0,2,5,7,4,6] i := by decide +kernel
theorem s45 : ∀ i : Fin 8, Cn ![1,3,0,2,6,4,7,5] i := by decide +kernel
theorem s46 : ∀ i : Fin 8, Cn ![1,3,0,2,6,7,4,5] i := by decide +kernel
theorem s47 : ∀ i : Fin 8, Cn ![1,3,0,2,6,7,5,4] i := by decide +kernel
theorem s48 : ∀ i : Fin 8, Cn ![1,3,0,2,7,6,4,5] i := by decide +kernel
theorem s49 : ∀ i : Fin 8, Cn ![1,3,0,2,7,6,5,4] i := by decide +kernel
theorem s50 : ∀ i : Fin 8, Cn ![2,0,3,1,4,5,6,7] i := by decide +kernel
theorem s51 : ∀ i : Fin 8, Cn ![2,0,3,1,4,5,7,6] i := by decide +kernel
theorem s52 : ∀ i : Fin 8, Cn ![2,0,3,1,5,4,6,7] i := by decide +kernel
theorem s53 : ∀ i : Fin 8, Cn ![2,0,3,1,5,4,7,6] i := by decide +kernel
theorem s54 : ∀ i : Fin 8, Cn ![2,0,3,1,5,7,4,6] i := by decide +kernel
theorem s55 : ∀ i : Fin 8, Cn ![2,0,3,1,6,4,7,5] i := by decide +kernel
theorem s56 : ∀ i : Fin 8, Cn ![2,0,3,1,6,7,4,5] i := by decide +kernel
theorem s57 : ∀ i : Fin 8, Cn ![2,0,3,1,6,7,5,4] i := by decide +kernel
theorem s58 : ∀ i : Fin 8, Cn ![2,0,3,1,7,6,4,5] i := by decide +kernel
theorem s59 : ∀ i : Fin 8, Cn ![2,0,3,1,7,6,5,4] i := by decide +kernel
theorem s60 : ∀ i : Fin 8, Cn ![2,3,0,1,4,5,6,7] i := by decide +kernel
theorem s61 : ∀ i : Fin 8, Cn ![2,3,0,1,4,5,7,6] i := by decide +kernel
theorem s62 : ∀ i : Fin 8, Cn ![2,3,0,1,5,4,6,7] i := by decide +kernel
theorem s63 : ∀ i : Fin 8, Cn ![2,3,0,1,5,4,7,6] i := by decide +kernel
theorem s64 : ∀ i : Fin 8, Cn ![2,3,0,1,5,7,4,6] i := by decide +kernel
theorem s65 : ∀ i : Fin 8, Cn ![2,3,0,1,6,4,7,5] i := by decide +kernel
theorem s66 : ∀ i : Fin 8, Cn ![2,3,0,1,6,7,4,5] i := by decide +kernel
theorem s67 : ∀ i : Fin 8, Cn ![2,3,0,1,6,7,5,4] i := by decide +kernel
theorem s68 : ∀ i : Fin 8, Cn ![2,3,0,1,7,6,4,5] i := by decide +kernel
theorem s69 : ∀ i : Fin 8, Cn ![2,3,0,1,7,6,5,4] i := by decide +kernel
theorem s70 : ∀ i : Fin 8, Cn ![2,3,1,0,4,5,6,7] i := by decide +kernel
theorem s71 : ∀ i : Fin 8, Cn ![2,3,1,0,4,5,7,6] i := by decide +kernel
theorem s72 : ∀ i : Fin 8, Cn ![2,3,1,0,5,4,6,7] i := by decide +kernel
theorem s73 : ∀ i : Fin 8, Cn ![2,3,1,0,5,4,7,6] i := by decide +kernel
theorem s74 : ∀ i : Fin 8, Cn ![2,3,1,0,5,7,4,6] i := by decide +kernel
theorem s75 : ∀ i : Fin 8, Cn ![2,3,1,0,6,4,7,5] i := by decide +kernel
theorem s76 : ∀ i : Fin 8, Cn ![2,3,1,0,6,7,4,5] i := by decide +kernel
theorem s77 : ∀ i : Fin 8, Cn ![2,3,1,0,6,7,5,4] i := by decide +kernel
theorem s78 : ∀ i : Fin 8, Cn ![2,3,1,0,7,6,4,5] i := by decide +kernel
theorem s79 : ∀ i : Fin 8, Cn ![2,3,1,0,7,6,5,4] i := by decide +kernel
theorem s80 : ∀ i : Fin 8, Cn ![2,3,1,7,0,6,4,5] i := by decide +kernel
theorem s81 : ∀ i : Fin 8, Cn ![2,3,1,7,0,6,5,4] i := by decide +kernel
theorem s82 : ∀ i : Fin 8, Cn ![2,3,6,0,7,1,4,5] i := by decide +kernel
theorem s83 : ∀ i : Fin 8, Cn ![2,3,6,0,7,1,5,4] i := by decide +kernel
theorem s84 : ∀ i : Fin 8, Cn ![2,3,6,7,0,1,4,5] i := by decide +kernel
theorem s85 : ∀ i : Fin 8, Cn ![2,3,6,7,0,1,5,4] i := by decide +kernel
theorem s86 : ∀ i : Fin 8, Cn ![2,3,6,7,1,0,4,5] i := by decide +kernel
theorem s87 : ∀ i : Fin 8, Cn ![2,3,6,7,1,0,5,4] i := by decide +kernel
theorem s88 : ∀ i : Fin 8, Cn ![2,3,7,6,0,1,4,5] i := by decide +kernel
theorem s89 : ∀ i : Fin 8, Cn ![2,3,7,6,0,1,5,4] i := by decide +kernel
theorem s90 : ∀ i : Fin 8, Cn ![2,3,7,6,1,0,4,5] i := by decide +kernel
theorem s91 : ∀ i : Fin 8, Cn ![2,3,7,6,1,0,5,4] i := by decide +kernel
theorem s92 : ∀ i : Fin 8, Cn ![3,2,0,1,4,5,6,7] i := by decide +kernel
theorem s93 : ∀ i : Fin 8, Cn ![3,2,0,1,4,5,7,6] i := by decide +kernel
theorem s94 : ∀ i : Fin 8, Cn ![3,2,0,1,5,4,6,7] i := by decide +kernel
theorem s95 : ∀ i : Fin 8, Cn ![3,2,0,1,5,4,7,6] i := by decide +kernel
theorem s96 : ∀ i : Fin 8, Cn ![3,2,0,1,5,7,4,6] i := by decide +kernel
theorem s97 : ∀ i : Fin 8, Cn ![3,2,0,1,6,4,7,5] i := by decide +kernel
theorem s98 : ∀ i : Fin 8, Cn ![3,2,0,1,6,7,4,5] i := by decide +kernel
theorem s99 : ∀ i : Fin 8, Cn ![3,2,0,1,6,7,5,4] i := by decide +kernel
theorem s100 : ∀ i : Fin 8, Cn ![3,2,0,1,7,6,4,5] i := by decide +kernel
theorem s101 : ∀ i : Fin 8, Cn ![3,2,0,1,7,6,5,4] i := by decide +kernel
theorem s102 : ∀ i : Fin 8, Cn ![3,2,1,0,4,5,6,7] i := by decide +kernel
theorem s103 : ∀ i : Fin 8, Cn ![3,2,1,0,4,5,7,6] i := by decide +kernel
theorem s104 : ∀ i : Fin 8, Cn ![3,2,1,0,5,4,6,7] i := by decide +kernel
theorem s105 : ∀ i : Fin 8, Cn ![3,2,1,0,5,4,7,6] i := by decide +kernel
theorem s106 : ∀ i : Fin 8, Cn ![3,2,1,0,5,7,4,6] i := by decide +kernel
theorem s107 : ∀ i : Fin 8, Cn ![3,2,1,0,6,4,7,5] i := by decide +kernel
theorem s108 : ∀ i : Fin 8, Cn ![3,2,1,0,6,7,4,5] i := by decide +kernel
theorem s109 : ∀ i : Fin 8, Cn ![3,2,1,0,6,7,5,4] i := by decide +kernel
theorem s110 : ∀ i : Fin 8, Cn ![3,2,1,0,7,6,4,5] i := by decide +kernel
theorem s111 : ∀ i : Fin 8, Cn ![3,2,1,0,7,6,5,4] i := by decide +kernel
theorem s112 : ∀ i : Fin 8, Cn ![3,2,1,7,0,6,4,5] i := by decide +kernel
theorem s113 : ∀ i : Fin 8, Cn ![3,2,1,7,0,6,5,4] i := by decide +kernel
theorem s114 : ∀ i : Fin 8, Cn ![3,2,6,0,7,1,4,5] i := by decide +kernel
theorem s115 : ∀ i : Fin 8, Cn ![3,2,6,0,7,1,5,4] i := by decide +kernel
theorem s116 : ∀ i : Fin 8, Cn ![3,2,6,7,0,1,4,5] i := by decide +kernel
theorem s117 : ∀ i : Fin 8, Cn ![3,2,6,7,0,1,5,4] i := by decide +kernel
theorem s118 : ∀ i : Fin 8, Cn ![3,2,6,7,1,0,4,5] i := by decide +kernel
theorem s119 : ∀ i : Fin 8, Cn ![3,2,6,7,1,0,5,4] i := by decide +kernel
theorem s120 : ∀ i : Fin 8, Cn ![3,2,7,6,0,1,4,5] i := by decide +kernel
theorem s121 : ∀ i : Fin 8, Cn ![3,2,7,6,0,1,5,4] i := by decide +kernel
theorem s122 : ∀ i : Fin 8, Cn ![3,2,7,6,1,0,4,5] i := by decide +kernel
theorem s123 : ∀ i : Fin 8, Cn ![3,2,7,6,1,0,5,4] i := by decide +kernel
theorem s124 : ∀ i : Fin 8, Cn ![3,5,0,1,6,7,2,4] i := by decide +kernel
theorem s125 : ∀ i : Fin 8, Cn ![3,5,0,1,7,6,2,4] i := by decide +kernel
theorem s126 : ∀ i : Fin 8, Cn ![3,5,1,0,6,7,2,4] i := by decide +kernel
theorem s127 : ∀ i : Fin 8, Cn ![3,5,1,0,7,6,2,4] i := by decide +kernel
theorem s128 : ∀ i : Fin 8, Cn ![3,5,1,7,0,6,2,4] i := by decide +kernel
theorem s129 : ∀ i : Fin 8, Cn ![3,5,6,0,7,1,2,4] i := by decide +kernel
theorem s130 : ∀ i : Fin 8, Cn ![3,5,6,7,0,1,2,4] i := by decide +kernel
theorem s131 : ∀ i : Fin 8, Cn ![3,5,6,7,1,0,2,4] i := by decide +kernel
theorem s132 : ∀ i : Fin 8, Cn ![3,5,7,6,0,1,2,4] i := by decide +kernel
theorem s133 : ∀ i : Fin 8, Cn ![3,5,7,6,1,0,2,4] i := by decide +kernel
theorem s134 : ∀ i : Fin 8, Cn ![4,2,0,1,6,7,5,3] i := by decide +kernel
theorem s135 : ∀ i : Fin 8, Cn ![4,2,0,1,7,6,5,3] i := by decide +kernel
theorem s136 : ∀ i : Fin 8, Cn ![4,2,1,0,6,7,5,3] i := by decide +kernel
theorem s137 : ∀ i : Fin 8, Cn ![4,2,1,0,7,6,5,3] i := by decide +kernel
theorem s138 : ∀ i : Fin 8, Cn ![4,2,1,7,0,6,5,3] i := by decide +kernel
theorem s139 : ∀ i : Fin 8, Cn ![4,2,6,0,7,1,5,3] i := by decide +kernel
theorem s140 : ∀ i : Fin 8, Cn ![4,2,6,7,0,1,5,3] i := by decide +kernel
theorem s141 : ∀ i : Fin 8, Cn ![4,2,6,7,1,0,5,3] i := by decide +kernel
theorem s142 : ∀ i : Fin 8, Cn ![4,2,7,6,0,1,5,3] i := by decide +kernel
theorem s143 : ∀ i : Fin 8, Cn ![4,2,7,6,1,0,5,3] i := by decide +kernel
theorem s144 : ∀ i : Fin 8, Cn ![4,5,0,1,6,7,2,3] i := by decide +kernel
theorem s145 : ∀ i : Fin 8, Cn ![4,5,0,1,6,7,3,2] i := by decide +kernel
theorem s146 : ∀ i : Fin 8, Cn ![4,5,0,1,7,6,2,3] i := by decide +kernel
theorem s147 : ∀ i : Fin 8, Cn ![4,5,0,1,7,6,3,2] i := by decide +kernel
theorem s148 : ∀ i : Fin 8, Cn ![4,5,1,0,6,7,2,3] i := by decide +kernel
theorem s149 : ∀ i : Fin 8, Cn ![4,5,1,0,6,7,3,2] i := by decide +kernel
theorem s150 : ∀ i : Fin 8, Cn ![4,5,1,0,7,6,2,3] i := by decide +kernel
theorem s151 : ∀ i : Fin 8, Cn ![4,5,1,0,7,6,3,2] i := by decide +kernel
theorem s152 : ∀ i : Fin 8, Cn ![4,5,1,7,0,6,2,3] i := by decide +kernel
theorem s153 : ∀ i : Fin 8, Cn ![4,5,1,7,0,6,3,2] i := by decide +kernel
theorem s154 : ∀ i : Fin 8, Cn ![4,5,6,0,7,1,2,3] i := by decide +kernel
theorem s155 : ∀ i : Fin 8, Cn ![4,5,6,0,7,1,3,2] i := by decide +kernel
theorem s156 : ∀ i : Fin 8, Cn ![4,5,6,7,0,1,2,3] i := by decide +kernel
theorem s157 : ∀ i : Fin 8, Cn ![4,5,6,7,0,1,3,2] i := by decide +kernel
theorem s158 : ∀ i : Fin 8, Cn ![4,5,6,7,1,0,2,3] i := by decide +kernel
theorem s159 : ∀ i : Fin 8, Cn ![4,5,6,7,1,0,3,2] i := by decide +kernel
theorem s160 : ∀ i : Fin 8, Cn ![4,5,6,7,1,3,0,2] i := by decide +kernel
theorem s161 : ∀ i : Fin 8, Cn ![4,5,6,7,2,0,3,1] i := by decide +kernel
theorem s162 : ∀ i : Fin 8, Cn ![4,5,6,7,2,3,0,1] i := by decide +kernel
theorem s163 : ∀ i : Fin 8, Cn ![4,5,6,7,2,3,1,0] i := by decide +kernel
theorem s164 : ∀ i : Fin 8, Cn ![4,5,6,7,3,2,0,1] i := by decide +kernel
theorem s165 : ∀ i : Fin 8, Cn ![4,5,6,7,3,2,1,0] i := by decide +kernel
theorem s166 : ∀ i : Fin 8, Cn ![4,5,7,6,0,1,2,3] i := by decide +kernel
theorem s167 : ∀ i : Fin 8, Cn ![4,5,7,6,0,1,3,2] i := by decide +kernel
theorem s168 : ∀ i : Fin 8, Cn ![4,5,7,6,1,0,2,3] i := by decide +kernel
theorem s169 : ∀ i : Fin 8, Cn ![4,5,7,6,1,0,3,2] i := by decide +kernel
theorem s170 : ∀ i : Fin 8, Cn ![4,5,7,6,1,3,0,2] i := by decide +kernel
theorem s171 : ∀ i : Fin 8, Cn ![4,5,7,6,2,0,3,1] i := by decide +kernel
theorem s172 : ∀ i : Fin 8, Cn ![4,5,7,6,2,3,0,1] i := by decide +kernel
theorem s173 : ∀ i : Fin 8, Cn ![4,5,7,6,2,3,1,0] i := by decide +kernel
theorem s174 : ∀ i : Fin 8, Cn ![4,5,7,6,3,2,0,1] i := by decide +kernel
theorem s175 : ∀ i : Fin 8, Cn ![4,5,7,6,3,2,1,0] i := by decide +kernel
theorem s176 : ∀ i : Fin 8, Cn ![5,4,0,1,6,7,2,3] i := by decide +kernel
theorem s177 : ∀ i : Fin 8, Cn ![5,4,0,1,6,7,3,2] i := by decide +kernel
theorem s178 : ∀ i : Fin 8, Cn ![5,4,0,1,7,6,2,3] i := by decide +kernel
theorem s179 : ∀ i : Fin 8, Cn ![5,4,0,1,7,6,3,2] i := by decide +kernel
theorem s180 : ∀ i : Fin 8, Cn ![5,4,1,0,6,7,2,3] i := by decide +kernel
theorem s181 : ∀ i : Fin 8, Cn ![5,4,1,0,6,7,3,2] i := by decide +kernel
theorem s182 : ∀ i : Fin 8, Cn ![5,4,1,0,7,6,2,3] i := by decide +kernel
theorem s183 : ∀ i : Fin 8, Cn ![5,4,1,0,7,6,3,2] i := by decide +kernel
theorem s184 : ∀ i : Fin 8, Cn ![5,4,1,7,0,6,2,3] i := by decide +kernel
theorem s185 : ∀ i : Fin 8, Cn ![5,4,1,7,0,6,3,2] i := by decide +kernel
theorem s186 : ∀ i : Fin 8, Cn ![5,4,6,0,7,1,2,3] i := by decide +kernel
theorem s187 : ∀ i : Fin 8, Cn ![5,4,6,0,7,1,3,2] i := by decide +kernel
theorem s188 : ∀ i : Fin 8, Cn ![5,4,6,7,0,1,2,3] i := by decide +kernel
theorem s189 : ∀ i : Fin 8, Cn ![5,4,6,7,0,1,3,2] i := by decide +kernel
theorem s190 : ∀ i : Fin 8, Cn ![5,4,6,7,1,0,2,3] i := by decide +kernel
theorem s191 : ∀ i : Fin 8, Cn ![5,4,6,7,1,0,3,2] i := by decide +kernel
theorem s192 : ∀ i : Fin 8, Cn ![5,4,6,7,1,3,0,2] i := by decide +kernel
theorem s193 : ∀ i : Fin 8, Cn ![5,4,6,7,2,0,3,1] i := by decide +kernel
theorem s194 : ∀ i : Fin 8, Cn ![5,4,6,7,2,3,0,1] i := by decide +kernel
theorem s195 : ∀ i : Fin 8, Cn ![5,4,6,7,2,3,1,0] i := by decide +kernel
theorem s196 : ∀ i : Fin 8, Cn ![5,4,6,7,3,2,0,1] i := by decide +kernel
theorem s197 : ∀ i : Fin 8, Cn ![5,4,6,7,3,2,1,0] i := by decide +kernel
theorem s198 : ∀ i : Fin 8, Cn ![5,4,7,6,0,1,2,3] i := by decide +kernel
theorem s199 : ∀ i : Fin 8, Cn ![5,4,7,6,0,1,3,2] i := by decide +kernel
theorem s200 : ∀ i : Fin 8, Cn ![5,4,7,6,1,0,2,3] i := by decide +kernel
theorem s201 : ∀ i : Fin 8, Cn ![5,4,7,6,1,0,3,2] i := by decide +kernel
theorem s202 : ∀ i : Fin 8, Cn ![5,4,7,6,1,3,0,2] i := by decide +kernel
theorem s203 : ∀ i : Fin 8, Cn ![5,4,7,6,2,0,3,1] i := by decide +kernel
theorem s204 : ∀ i : Fin 8, Cn ![5,4,7,6,2,3,0,1] i := by decide +kernel
theorem s205 : ∀ i : Fin 8, Cn ![5,4,7,6,2,3,1,0] i := by decide +kernel
theorem s206 : ∀ i : Fin 8, Cn ![5,4,7,6,3,2,0,1] i := by decide +kernel
theorem s207 : ∀ i : Fin 8, Cn ![5,4,7,6,3,2,1,0] i := by decide +kernel
theorem s208 : ∀ i : Fin 8, Cn ![5,7,4,6,0,1,2,3] i := by decide +kernel
theorem s209 : ∀ i : Fin 8, Cn ![5,7,4,6,0,1,3,2] i := by decide +kernel
theorem s210 : ∀ i : Fin 8, Cn ![5,7,4,6,1,0,2,3] i := by decide +kernel
theorem s211 : ∀ i : Fin 8, Cn ![5,7,4,6,1,0,3,2] i := by decide +kernel
theorem s212 : ∀ i : Fin 8, Cn ![5,7,4,6,1,3,0,2] i := by decide +kernel
theorem s213 : ∀ i : Fin 8, Cn ![5,7,4,6,2,0,3,1] i := by decide +kernel
theorem s214 : ∀ i : Fin 8, Cn ![5,7,4,6,2,3,0,1] i := by decide +kernel
theorem s215 : ∀ i : Fin 8, Cn ![5,7,4,6,2,3,1,0] i := by decide +kernel
theorem s216 : ∀ i : Fin 8, Cn ![5,7,4,6,3,2,0,1] i := by decide +kernel
theorem s217 : ∀ i : Fin 8, Cn ![5,7,4,6,3,2,1,0] i := by decide +kernel
theorem s218 : ∀ i : Fin 8, Cn ![6,4,7,5,0,1,2,3] i := by decide +kernel
theorem s219 : ∀ i : Fin 8, Cn ![6,4,7,5,0,1,3,2] i := by decide +kernel
theorem s220 : ∀ i : Fin 8, Cn ![6,4,7,5,1,0,2,3] i := by decide +kernel
theorem s221 : ∀ i : Fin 8, Cn ![6,4,7,5,1,0,3,2] i := by decide +kernel
theorem s222 : ∀ i : Fin 8, Cn ![6,4,7,5,1,3,0,2] i := by decide +kernel
theorem s223 : ∀ i : Fin 8, Cn ![6,4,7,5,2,0,3,1] i := by decide +kernel
theorem s224 : ∀ i : Fin 8, Cn ![6,4,7,5,2,3,0,1] i := by decide +kernel
theorem s225 : ∀ i : Fin 8, Cn ![6,4,7,5,2,3,1,0] i := by decide +kernel
theorem s226 : ∀ i : Fin 8, Cn ![6,4,7,5,3,2,0,1] i := by decide +kernel
theorem s227 : ∀ i : Fin 8, Cn ![6,4,7,5,3,2,1,0] i := by decide +kernel
theorem s228 : ∀ i : Fin 8, Cn ![6,7,4,5,0,1,2,3] i := by decide +kernel
theorem s229 : ∀ i : Fin 8, Cn ![6,7,4,5,0,1,3,2] i := by decide +kernel
theorem s230 : ∀ i : Fin 8, Cn ![6,7,4,5,1,0,2,3] i := by decide +kernel
theorem s231 : ∀ i : Fin 8, Cn ![6,7,4,5,1,0,3,2] i := by decide +kernel
theorem s232 : ∀ i : Fin 8, Cn ![6,7,4,5,1,3,0,2] i := by decide +kernel
theorem s233 : ∀ i : Fin 8, Cn ![6,7,4,5,2,0,3,1] i := by decide +kernel
theorem s234 : ∀ i : Fin 8, Cn ![6,7,4,5,2,3,0,1] i := by decide +kernel
theorem s235 : ∀ i : Fin 8, Cn ![6,7,4,5,2,3,1,0] i := by decide +kernel
theorem s236 : ∀ i : Fin 8, Cn ![6,7,4,5,3,2,0,1] i := by decide +kernel
theorem s237 : ∀ i : Fin 8, Cn ![6,7,4,5,3,2,1,0] i := by decide +kernel
theorem s238 : ∀ i : Fin 8, Cn ![6,7,5,4,0,1,2,3] i := by decide +kernel
theorem s239 : ∀ i : Fin 8, Cn ![6,7,5,4,0,1,3,2] i := by decide +kernel
theorem s240 : ∀ i : Fin 8, Cn ![6,7,5,4,1,0,2,3] i := by decide +kernel
theorem s241 : ∀ i : Fin 8, Cn ![6,7,5,4,1,0,3,2] i := by decide +kernel
theorem s242 : ∀ i : Fin 8, Cn ![6,7,5,4,1,3,0,2] i := by decide +kernel
theorem s243 : ∀ i : Fin 8, Cn ![6,7,5,4,2,0,3,1] i := by decide +kernel
theorem s244 : ∀ i : Fin 8, Cn ![6,7,5,4,2,3,0,1] i := by decide +kernel
theorem s245 : ∀ i : Fin 8, Cn ![6,7,5,4,2,3,1,0] i := by decide +kernel
theorem s246 : ∀ i : Fin 8, Cn ![6,7,5,4,3,2,0,1] i := by decide +kernel
theorem s247 : ∀ i : Fin 8, Cn ![6,7,5,4,3,2,1,0] i := by decide +kernel
theorem s248 : ∀ i : Fin 8, Cn ![7,6,4,5,0,1,2,3] i := by decide +kernel
theorem s249 : ∀ i : Fin 8, Cn ![7,6,4,5,0,1,3,2] i := by decide +kernel
theorem s250 : ∀ i : Fin 8, Cn ![7,6,4,5,1,0,2,3] i := by decide +kernel
theorem s251 : ∀ i : Fin 8, Cn ![7,6,4,5,1,0,3,2] i := by decide +kernel
theorem s252 : ∀ i : Fin 8, Cn ![7,6,4,5,1,3,0,2] i := by decide +kernel
theorem s253 : ∀ i : Fin 8, Cn ![7,6,4,5,2,0,3,1] i := by decide +kernel
theorem s254 : ∀ i : Fin 8, Cn ![7,6,4,5,2,3,0,1] i := by decide +kernel
theorem s255 : ∀ i : Fin 8, Cn ![7,6,4,5,2,3,1,0] i := by decide +kernel
theorem s256 : ∀ i : Fin 8, Cn ![7,6,4,5,3,2,0,1] i := by decide +kernel
theorem s257 : ∀ i : Fin 8, Cn ![7,6,4,5,3,2,1,0] i := by decide +kernel
theorem s258 : ∀ i : Fin 8, Cn ![7,6,5,4,0,1,2,3] i := by decide +kernel
theorem s259 : ∀ i : Fin 8, Cn ![7,6,5,4,0,1,3,2] i := by decide +kernel
theorem s260 : ∀ i : Fin 8, Cn ![7,6,5,4,1,0,2,3] i := by decide +kernel
theorem s261 : ∀ i : Fin 8, Cn ![7,6,5,4,1,0,3,2] i := by decide +kernel
theorem s262 : ∀ i : Fin 8, Cn ![7,6,5,4,1,3,0,2] i := by decide +kernel
theorem s263 : ∀ i : Fin 8, Cn ![7,6,5,4,2,0,3,1] i := by decide +kernel
theorem s264 : ∀ i : Fin 8, Cn ![7,6,5,4,2,3,0,1] i := by decide +kernel
theorem s265 : ∀ i : Fin 8, Cn ![7,6,5,4,2,3,1,0] i := by decide +kernel
theorem s266 : ∀ i : Fin 8, Cn ![7,6,5,4,3,2,0,1] i := by decide +kernel
theorem s267 : ∀ i : Fin 8, Cn ![7,6,5,4,3,2,1,0] i := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem list8 : ∀ f ∈ L8, ∀ i : Fin 8, Cn f i := by
  unfold L8
  exact List.forall_mem_cons.2 ⟨s0, List.forall_mem_cons.2 ⟨s1, List.forall_mem_cons.2 ⟨s2, List.forall_mem_cons.2 ⟨s3, List.forall_mem_cons.2 ⟨s4, List.forall_mem_cons.2 ⟨s5, List.forall_mem_cons.2 ⟨s6, List.forall_mem_cons.2 ⟨s7, List.forall_mem_cons.2 ⟨s8, List.forall_mem_cons.2 ⟨s9, List.forall_mem_cons.2 ⟨s10, List.forall_mem_cons.2 ⟨s11, List.forall_mem_cons.2 ⟨s12, List.forall_mem_cons.2 ⟨s13, List.forall_mem_cons.2 ⟨s14, List.forall_mem_cons.2 ⟨s15, List.forall_mem_cons.2 ⟨s16, List.forall_mem_cons.2 ⟨s17, List.forall_mem_cons.2 ⟨s18, List.forall_mem_cons.2 ⟨s19, List.forall_mem_cons.2 ⟨s20, List.forall_mem_cons.2 ⟨s21, List.forall_mem_cons.2 ⟨s22, List.forall_mem_cons.2 ⟨s23, List.forall_mem_cons.2 ⟨s24, List.forall_mem_cons.2 ⟨s25, List.forall_mem_cons.2 ⟨s26, List.forall_mem_cons.2 ⟨s27, List.forall_mem_cons.2 ⟨s28, List.forall_mem_cons.2 ⟨s29, List.forall_mem_cons.2 ⟨s30, List.forall_mem_cons.2 ⟨s31, List.forall_mem_cons.2 ⟨s32, List.forall_mem_cons.2 ⟨s33, List.forall_mem_cons.2 ⟨s34, List.forall_mem_cons.2 ⟨s35, List.forall_mem_cons.2 ⟨s36, List.forall_mem_cons.2 ⟨s37, List.forall_mem_cons.2 ⟨s38, List.forall_mem_cons.2 ⟨s39, List.forall_mem_cons.2 ⟨s40, List.forall_mem_cons.2 ⟨s41, List.forall_mem_cons.2 ⟨s42, List.forall_mem_cons.2 ⟨s43, List.forall_mem_cons.2 ⟨s44, List.forall_mem_cons.2 ⟨s45, List.forall_mem_cons.2 ⟨s46, List.forall_mem_cons.2 ⟨s47, List.forall_mem_cons.2 ⟨s48, List.forall_mem_cons.2 ⟨s49, List.forall_mem_cons.2 ⟨s50, List.forall_mem_cons.2 ⟨s51, List.forall_mem_cons.2 ⟨s52, List.forall_mem_cons.2 ⟨s53, List.forall_mem_cons.2 ⟨s54, List.forall_mem_cons.2 ⟨s55, List.forall_mem_cons.2 ⟨s56, List.forall_mem_cons.2 ⟨s57, List.forall_mem_cons.2 ⟨s58, List.forall_mem_cons.2 ⟨s59, List.forall_mem_cons.2 ⟨s60, List.forall_mem_cons.2 ⟨s61, List.forall_mem_cons.2 ⟨s62, List.forall_mem_cons.2 ⟨s63, List.forall_mem_cons.2 ⟨s64, List.forall_mem_cons.2 ⟨s65, List.forall_mem_cons.2 ⟨s66, List.forall_mem_cons.2 ⟨s67, List.forall_mem_cons.2 ⟨s68, List.forall_mem_cons.2 ⟨s69, List.forall_mem_cons.2 ⟨s70, List.forall_mem_cons.2 ⟨s71, List.forall_mem_cons.2 ⟨s72, List.forall_mem_cons.2 ⟨s73, List.forall_mem_cons.2 ⟨s74, List.forall_mem_cons.2 ⟨s75, List.forall_mem_cons.2 ⟨s76, List.forall_mem_cons.2 ⟨s77, List.forall_mem_cons.2 ⟨s78, List.forall_mem_cons.2 ⟨s79, List.forall_mem_cons.2 ⟨s80, List.forall_mem_cons.2 ⟨s81, List.forall_mem_cons.2 ⟨s82, List.forall_mem_cons.2 ⟨s83, List.forall_mem_cons.2 ⟨s84, List.forall_mem_cons.2 ⟨s85, List.forall_mem_cons.2 ⟨s86, List.forall_mem_cons.2 ⟨s87, List.forall_mem_cons.2 ⟨s88, List.forall_mem_cons.2 ⟨s89, List.forall_mem_cons.2 ⟨s90, List.forall_mem_cons.2 ⟨s91, List.forall_mem_cons.2 ⟨s92, List.forall_mem_cons.2 ⟨s93, List.forall_mem_cons.2 ⟨s94, List.forall_mem_cons.2 ⟨s95, List.forall_mem_cons.2 ⟨s96, List.forall_mem_cons.2 ⟨s97, List.forall_mem_cons.2 ⟨s98, List.forall_mem_cons.2 ⟨s99, List.forall_mem_cons.2 ⟨s100, List.forall_mem_cons.2 ⟨s101, List.forall_mem_cons.2 ⟨s102, List.forall_mem_cons.2 ⟨s103, List.forall_mem_cons.2 ⟨s104, List.forall_mem_cons.2 ⟨s105, List.forall_mem_cons.2 ⟨s106, List.forall_mem_cons.2 ⟨s107, List.forall_mem_cons.2 ⟨s108, List.forall_mem_cons.2 ⟨s109, List.forall_mem_cons.2 ⟨s110, List.forall_mem_cons.2 ⟨s111, List.forall_mem_cons.2 ⟨s112, List.forall_mem_cons.2 ⟨s113, List.forall_mem_cons.2 ⟨s114, List.forall_mem_cons.2 ⟨s115, List.forall_mem_cons.2 ⟨s116, List.forall_mem_cons.2 ⟨s117, List.forall_mem_cons.2 ⟨s118, List.forall_mem_cons.2 ⟨s119, List.forall_mem_cons.2 ⟨s120, List.forall_mem_cons.2 ⟨s121, List.forall_mem_cons.2 ⟨s122, List.forall_mem_cons.2 ⟨s123, List.forall_mem_cons.2 ⟨s124, List.forall_mem_cons.2 ⟨s125, List.forall_mem_cons.2 ⟨s126, List.forall_mem_cons.2 ⟨s127, List.forall_mem_cons.2 ⟨s128, List.forall_mem_cons.2 ⟨s129, List.forall_mem_cons.2 ⟨s130, List.forall_mem_cons.2 ⟨s131, List.forall_mem_cons.2 ⟨s132, List.forall_mem_cons.2 ⟨s133, List.forall_mem_cons.2 ⟨s134, List.forall_mem_cons.2 ⟨s135, List.forall_mem_cons.2 ⟨s136, List.forall_mem_cons.2 ⟨s137, List.forall_mem_cons.2 ⟨s138, List.forall_mem_cons.2 ⟨s139, List.forall_mem_cons.2 ⟨s140, List.forall_mem_cons.2 ⟨s141, List.forall_mem_cons.2 ⟨s142, List.forall_mem_cons.2 ⟨s143, List.forall_mem_cons.2 ⟨s144, List.forall_mem_cons.2 ⟨s145, List.forall_mem_cons.2 ⟨s146, List.forall_mem_cons.2 ⟨s147, List.forall_mem_cons.2 ⟨s148, List.forall_mem_cons.2 ⟨s149, List.forall_mem_cons.2 ⟨s150, List.forall_mem_cons.2 ⟨s151, List.forall_mem_cons.2 ⟨s152, List.forall_mem_cons.2 ⟨s153, List.forall_mem_cons.2 ⟨s154, List.forall_mem_cons.2 ⟨s155, List.forall_mem_cons.2 ⟨s156, List.forall_mem_cons.2 ⟨s157, List.forall_mem_cons.2 ⟨s158, List.forall_mem_cons.2 ⟨s159, List.forall_mem_cons.2 ⟨s160, List.forall_mem_cons.2 ⟨s161, List.forall_mem_cons.2 ⟨s162, List.forall_mem_cons.2 ⟨s163, List.forall_mem_cons.2 ⟨s164, List.forall_mem_cons.2 ⟨s165, List.forall_mem_cons.2 ⟨s166, List.forall_mem_cons.2 ⟨s167, List.forall_mem_cons.2 ⟨s168, List.forall_mem_cons.2 ⟨s169, List.forall_mem_cons.2 ⟨s170, List.forall_mem_cons.2 ⟨s171, List.forall_mem_cons.2 ⟨s172, List.forall_mem_cons.2 ⟨s173, List.forall_mem_cons.2 ⟨s174, List.forall_mem_cons.2 ⟨s175, List.forall_mem_cons.2 ⟨s176, List.forall_mem_cons.2 ⟨s177, List.forall_mem_cons.2 ⟨s178, List.forall_mem_cons.2 ⟨s179, List.forall_mem_cons.2 ⟨s180, List.forall_mem_cons.2 ⟨s181, List.forall_mem_cons.2 ⟨s182, List.forall_mem_cons.2 ⟨s183, List.forall_mem_cons.2 ⟨s184, List.forall_mem_cons.2 ⟨s185, List.forall_mem_cons.2 ⟨s186, List.forall_mem_cons.2 ⟨s187, List.forall_mem_cons.2 ⟨s188, List.forall_mem_cons.2 ⟨s189, List.forall_mem_cons.2 ⟨s190, List.forall_mem_cons.2 ⟨s191, List.forall_mem_cons.2 ⟨s192, List.forall_mem_cons.2 ⟨s193, List.forall_mem_cons.2 ⟨s194, List.forall_mem_cons.2 ⟨s195, List.forall_mem_cons.2 ⟨s196, List.forall_mem_cons.2 ⟨s197, List.forall_mem_cons.2 ⟨s198, List.forall_mem_cons.2 ⟨s199, List.forall_mem_cons.2 ⟨s200, List.forall_mem_cons.2 ⟨s201, List.forall_mem_cons.2 ⟨s202, List.forall_mem_cons.2 ⟨s203, List.forall_mem_cons.2 ⟨s204, List.forall_mem_cons.2 ⟨s205, List.forall_mem_cons.2 ⟨s206, List.forall_mem_cons.2 ⟨s207, List.forall_mem_cons.2 ⟨s208, List.forall_mem_cons.2 ⟨s209, List.forall_mem_cons.2 ⟨s210, List.forall_mem_cons.2 ⟨s211, List.forall_mem_cons.2 ⟨s212, List.forall_mem_cons.2 ⟨s213, List.forall_mem_cons.2 ⟨s214, List.forall_mem_cons.2 ⟨s215, List.forall_mem_cons.2 ⟨s216, List.forall_mem_cons.2 ⟨s217, List.forall_mem_cons.2 ⟨s218, List.forall_mem_cons.2 ⟨s219, List.forall_mem_cons.2 ⟨s220, List.forall_mem_cons.2 ⟨s221, List.forall_mem_cons.2 ⟨s222, List.forall_mem_cons.2 ⟨s223, List.forall_mem_cons.2 ⟨s224, List.forall_mem_cons.2 ⟨s225, List.forall_mem_cons.2 ⟨s226, List.forall_mem_cons.2 ⟨s227, List.forall_mem_cons.2 ⟨s228, List.forall_mem_cons.2 ⟨s229, List.forall_mem_cons.2 ⟨s230, List.forall_mem_cons.2 ⟨s231, List.forall_mem_cons.2 ⟨s232, List.forall_mem_cons.2 ⟨s233, List.forall_mem_cons.2 ⟨s234, List.forall_mem_cons.2 ⟨s235, List.forall_mem_cons.2 ⟨s236, List.forall_mem_cons.2 ⟨s237, List.forall_mem_cons.2 ⟨s238, List.forall_mem_cons.2 ⟨s239, List.forall_mem_cons.2 ⟨s240, List.forall_mem_cons.2 ⟨s241, List.forall_mem_cons.2 ⟨s242, List.forall_mem_cons.2 ⟨s243, List.forall_mem_cons.2 ⟨s244, List.forall_mem_cons.2 ⟨s245, List.forall_mem_cons.2 ⟨s246, List.forall_mem_cons.2 ⟨s247, List.forall_mem_cons.2 ⟨s248, List.forall_mem_cons.2 ⟨s249, List.forall_mem_cons.2 ⟨s250, List.forall_mem_cons.2 ⟨s251, List.forall_mem_cons.2 ⟨s252, List.forall_mem_cons.2 ⟨s253, List.forall_mem_cons.2 ⟨s254, List.forall_mem_cons.2 ⟨s255, List.forall_mem_cons.2 ⟨s256, List.forall_mem_cons.2 ⟨s257, List.forall_mem_cons.2 ⟨s258, List.forall_mem_cons.2 ⟨s259, List.forall_mem_cons.2 ⟨s260, List.forall_mem_cons.2 ⟨s261, List.forall_mem_cons.2 ⟨s262, List.forall_mem_cons.2 ⟨s263, List.forall_mem_cons.2 ⟨s264, List.forall_mem_cons.2 ⟨s265, List.forall_mem_cons.2 ⟨s266, List.forall_mem_cons.2 ⟨s267, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem inj_of_Cn (f : Fin 8 → Fin 8) (h : ∀ i : Fin 8, Cn f i) : Function.Injective f := by
  intro i j e
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (fun h' => hne (Fin.ext h')) with hlt | hgt
  · exact (h j i hlt).1 e.symm
  · exact (h i j hgt).1 e

theorem noblk_of_Cn (f : Fin 8 → Fin 8) (h : ∀ i : Fin 8, Cn f i) : ∀ i j : Fin 8, ¬ blk f i j := by
  intro i j
  rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact (h j i hlt).2.2
  · have hij : i = j := Fin.ext heq
    subst hij
    intro hb
    exact lt_irrefl _ hb.1
  · exact (h i j hgt).2.1

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 1000000 in
theorem nodup8 : L8.Nodup := by
  decide +kernel

theorem mem_of_stable (μ : Equiv.Perm (Fin 8)) (h : IsStable I8 μ) : (⇑μ) ∈ L8 := by
  have hs := (stable_iff μ).1 h
  set f : Fin 8 → Fin 8 := ⇑μ with hf
  have hC : ∀ i : Fin 8, Cn f i := by
    intro i j hj
    refine ⟨?_, hs i j, hs j i⟩
    intro e
    have : i = j := μ.injective e
    omega
  have hP := search8
  have c1 : Cn ![f 0,f 1,0,0,0,0,0,0] 1 := Cn_congr f _ 1 (by
    intro j hj; fin_cases j <;> first | rfl | (exfalso; revert hj; decide)) (hC 1)
  have c2 : Cn ![f 0,f 1,f 2,0,0,0,0,0] 2 := Cn_congr f _ 2 (by
    intro j hj; fin_cases j <;> first | rfl | (exfalso; revert hj; decide)) (hC 2)
  have c3 : Cn ![f 0,f 1,f 2,f 3,0,0,0,0] 3 := Cn_congr f _ 3 (by
    intro j hj; fin_cases j <;> first | rfl | (exfalso; revert hj; decide)) (hC 3)
  have c4 : Cn ![f 0,f 1,f 2,f 3,f 4,0,0,0] 4 := Cn_congr f _ 4 (by
    intro j hj; fin_cases j <;> first | rfl | (exfalso; revert hj; decide)) (hC 4)
  have c5 : Cn ![f 0,f 1,f 2,f 3,f 4,f 5,0,0] 5 := Cn_congr f _ 5 (by
    intro j hj; fin_cases j <;> first | rfl | (exfalso; revert hj; decide)) (hC 5)
  have c6 : Cn ![f 0,f 1,f 2,f 3,f 4,f 5,f 6,0] 6 := Cn_congr f _ 6 (by
    intro j hj; fin_cases j <;> first | rfl | (exfalso; revert hj; decide)) (hC 6)
  have c7 : Cn ![f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7] 7 := Cn_congr f _ 7 (by
    intro j hj; fin_cases j <;> first | rfl | (exfalso; revert hj; decide)) (hC 7)
  have key := hP (f 0) (f 1) c1 (f 2) c2 (f 3) c3 (f 4) c4 (f 5) c5 (f 6) c6 (f 7) c7
  have e : ![f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7] = f := by
    funext j; fin_cases j <;> rfl
  rw [e] at key
  exact key

set_option maxRecDepth 100000 in
theorem count8 : numStable I8 = 268 := by
  have inj : Function.Injective (fun x : {μ : Equiv.Perm (Fin 8) // IsStable I8 μ} =>
      (⟨⇑x.1, List.mem_toFinset.2 (mem_of_stable x.1 x.2)⟩ : {f // f ∈ L8.toFinset})) := by
    intro x y hxy
    apply Subtype.ext
    apply DFunLike.coe_injective
    exact congrArg Subtype.val hxy
  have surj : Function.Surjective (fun x : {μ : Equiv.Perm (Fin 8) // IsStable I8 μ} =>
      (⟨⇑x.1, List.mem_toFinset.2 (mem_of_stable x.1 x.2)⟩ : {f // f ∈ L8.toFinset})) := by
    rintro ⟨f, hf⟩
    have hfL := List.mem_toFinset.1 hf
    have hCn := list8 f hfL
    have hst := noblk_of_Cn f hCn
    have hbij : Function.Bijective f := (Finite.injective_iff_bijective).1 (inj_of_Cn f hCn)
    refine ⟨⟨Equiv.ofBijective f hbij, (stable_iff _).2 ?_⟩, ?_⟩
    · intro i j; simpa using hst i j
    · apply Subtype.ext; rfl
  rw [numStable, Nat.card_congr (Equiv.ofBijective _ ⟨inj, surj⟩), Nat.card_eq_fintype_card,
    Fintype.card_coe, List.toFinset_card_of_nodup nodup8]
  rfl

theorem latin8 : IsLatin I8 := by
  intro m w
  show (M8 m w : ℕ) + (W8 w m : ℕ) = 8 - 1
  revert m w
  decide

end OMA.H_oeis_a351413_order8

theorem OMA.solution : OMA.R_oeis_a351413_R1.H1 :=
  ⟨OMA.H_oeis_a351413_order8.I8, OMA.H_oeis_a351413_order8.latin8, OMA.H_oeis_a351413_order8.count8⟩
