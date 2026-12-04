import OMAStatements.S_mo_480418
import Mathlib
open OMA.S_mo_480418

def leD {n : ℕ} (f g : {f : Fin n → Fin n // f ∈ Dset n}) : Prop := ∀ i, f.1 i ≤ g.1 i

def infD {n : ℕ} (f g : {f : Fin n → Fin n // f ∈ Dset n}) : {f : Fin n → Fin n // f ∈ Dset n} := by
 refine ⟨fun i => min (f.1 i) (g.1 i), ?_⟩
 have hf : (∀ i, i ≤ f.1 i) ∧ ∀ i j, i ≤ j → j ≤ f.1 i → f.1 i ≤ f.1 j := by simpa [Dset] using f.property
 have hg : (∀ i, i ≤ g.1 i) ∧ ∀ i j, i ≤ j → j ≤ g.1 i → g.1 i ≤ g.1 j := by simpa [Dset] using g.property
 simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
 · intro i; rw [le_min_iff]; exact ⟨hf.1 i, hg.1 i⟩
 · intro i j hij hji; apply min_le_min
   · exact hf.2 i j hij (le_trans hji (min_le_left _ _))
   · exact hg.2 i j hij (le_trans hji (min_le_right _ _))

def supD {n : ℕ} (f g : {f : Fin n → Fin n // f ∈ Dset n}) : {f : Fin n → Fin n // f ∈ Dset n} := by
 refine ⟨fun i => max (f.1 i) (g.1 i), ?_⟩
 have hf : (∀ i, i ≤ f.1 i) ∧ ∀ i j, i ≤ j → j ≤ f.1 i → f.1 i ≤ f.1 j := by simpa [Dset] using f.property
 have hg : (∀ i, i ≤ g.1 i) ∧ ∀ i j, i ≤ j → j ≤ g.1 i → g.1 i ≤ g.1 j := by simpa [Dset] using g.property
 simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
 · intro i; exact le_trans (hf.1 i) (le_max_left _ _)
 · intro i j hij _; apply max_le_max
   · rcases le_total j (f.1 i) with h|h
     · exact hf.2 i j hij h
     · exact le_trans h (hf.1 j)
   · rcases le_total j (g.1 i) with h|h
     · exact hg.2 i j hij h
     · exact le_trans h (hg.1 j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_480418.main := by
 constructor
 · intro n hn; interval_cases n <;> decide +kernel
 · intro n
   let L : DistribLattice {f : Fin n → Fin n // f ∈ Dset n} := {
    le := leD
    le_refl := by intro a i; rfl
    le_trans := by intro a b c h k i; exact le_trans (h i) (k i)
    le_antisymm := by intro a b h k; exact Subtype.ext (funext fun i => le_antisymm (h i) (k i))
    inf := infD
    inf_le_left := by intro a b i; exact min_le_left _ _
    inf_le_right := by intro a b i; exact min_le_right _ _
    le_inf := by intro a b c h k i; exact le_min (h i) (k i)
    sup := supD
    le_sup_left := by intro a b i; exact le_max_left _ _
    le_sup_right := by intro a b i; exact le_max_right _ _
    sup_le := by intro a b c h k i; exact max_le (h i) (k i)
    le_sup_inf := by intro a b c i; exact le_sup_inf}
   exact ⟨L, fun _ _ => Iff.rfl⟩
