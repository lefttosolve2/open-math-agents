import OMAStatements.S_mo_412664
import Mathlib

private lemma strictMono_bound_412664 {s t : ℕ} (g : Fin s → Fin t) (hg : StrictMono g) :
    ∀ d : ℕ, ∀ i : Fin s, i.val + d + 1 = s → (g i).val + d + 1 ≤ t := by
  intro d
  induction d with
  | zero =>
    intro i _
    have := (g i).isLt
    omega
  | succ d ih =>
    intro i hi
    have hlt : i.val + 1 < s := by omega
    have h1 := ih ⟨i.val + 1, hlt⟩ (by simp only; omega)
    have h2 : g i < g ⟨i.val + 1, hlt⟩ := hg (by rw [Fin.lt_def]; simp)
    have h3 : (g i).val < (g ⟨i.val + 1, hlt⟩).val := h2
    omega

private lemma subset_prec_412664 {n : ℕ} {x y : Finset (Fin n)} (h : x ⊆ y) :
    OMA.S_mo_412664.prec x y := by
  refine ⟨Finset.card_le_card h, ?_⟩
  intro k hx hy
  have hex : ∀ i : Fin x.card, ∃ j : Fin y.card,
      y.orderEmbOfFin rfl j = x.orderEmbOfFin rfl i := by
    intro i
    have hmem : x.orderEmbOfFin rfl i ∈ y := h (Finset.orderEmbOfFin_mem x rfl i)
    have hr : x.orderEmbOfFin rfl i ∈ Set.range (y.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr hmem
    exact hr
  choose g hg using hex
  have hmono : StrictMono g := by
    intro i i' hii
    have hlt : x.orderEmbOfFin rfl i < x.orderEmbOfFin rfl i' :=
      (x.orderEmbOfFin rfl).strictMono hii
    rw [← hg i, ← hg i'] at hlt
    exact (y.orderEmbOfFin rfl).lt_iff_lt.mp hlt
  have hb := strictMono_bound_412664 g hmono k ⟨x.card - 1 - k, by omega⟩ (by simp only; omega)
  rw [← hg ⟨x.card - 1 - k, by omega⟩]
  apply (y.orderEmbOfFin rfl).monotone
  rw [Fin.le_def]
  simp only
  omega

theorem OMA.solution : type_of% @OMA.S_mo_412664.main := by
  intro n A hA
  have hA' : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) := by
    intro a ha b hb hab hsub
    exact hA ha hb hab (subset_prec_412664 hsub)
  have hs := hA'.sperner
  simpa using hs
