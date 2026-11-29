import OMAReductions.R_opg_exact_colorings_of_graphs_R1
import Mathlib

namespace ExactColRamsey

open Filter

theorem ramsey {c : ℕ} (col : Sym2 ℕ → Fin c) :
    ∃ S : Set ℕ, S.Infinite ∧ ∃ k : Fin c, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col s(x, y) = k := by
  classical
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have h1 : ∀ x : ℕ, ∃ k : Fin c, ∀ᶠ y in (U : Filter ℕ), col s(x, y) = k := by
    intro x
    exact Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun y => ⟨_, rfl⟩)
  choose g hg using h1
  obtain ⟨k, hk⟩ : ∃ k : Fin c, ∀ᶠ x in (U : Filter ℕ), g x = k :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun x => ⟨_, rfl⟩)
  have hstep : ∀ F : Finset ℕ, ∃ y : ℕ, g y = k ∧ (∀ x ∈ F, x < y) ∧
      ((∀ x ∈ F, g x = k) → ∀ x ∈ F, col s(x, y) = k) := by
    intro F
    have e2 : ∀ᶠ y in (U : Filter ℕ), ∀ x ∈ F, x < y :=
      (eventually_all_finset F).mpr fun x _ => hU (eventually_gt_atTop x)
    by_cases hF : ∀ x ∈ F, g x = k
    · have e1 : ∀ᶠ y in (U : Filter ℕ), ∀ x ∈ F, col s(x, y) = k :=
        (eventually_all_finset F).mpr fun x hx => by
          have := hg x
          rwa [hF x hx] at this
      obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := ((hk.and e2).and e1).exists
      exact ⟨y, hy1, hy2, fun _ => hy3⟩
    · obtain ⟨y, hy1, hy2⟩ := (hk.and e2).exists
      exact ⟨y, hy1, hy2, fun h => absurd h hF⟩
  choose nxt hn1 hn2 hn3 using hstep
  obtain ⟨Fs, hF0, hFs⟩ : ∃ Fs : ℕ → Finset ℕ, Fs 0 = ∅ ∧
      ∀ n, Fs (n + 1) = insert (nxt (Fs n)) (Fs n) :=
    ⟨fun n => Nat.rec ∅ (fun _ F => insert (nxt F) F) n, rfl, fun n => rfl⟩
  have hA : ∀ n, ∀ x ∈ Fs n, g x = k := by
    intro n
    induction n with
    | zero => intro x hx; rw [hF0] at hx; exact absurd hx (Finset.notMem_empty x)
    | succ n ih =>
      intro x hx
      rw [hFs] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hn1 _
      · exact ih x hx
  have hgood : ∀ n, ∀ x ∈ Fs n, ∀ y ∈ Fs n, x ≠ y → col s(x, y) = k := by
    intro n
    induction n with
    | zero => intro x hx; rw [hF0] at hx; exact absurd hx (Finset.notMem_empty x)
    | succ n ih =>
      intro x hx y hy hxy
      rw [hFs] at hx hy
      rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hy with rfl | hy
      · exact absurd rfl hxy
      · rw [Sym2.eq_swap]; exact hn3 _ (hA n) y hy
      · exact hn3 _ (hA n) x hx
      · exact ih x hx y hy hxy
  have hmono : ∀ n m, n ≤ m → Fs n ⊆ Fs m := by
    intro n m h
    induction h with
    | refl => exact subset_rfl
    | step _ ih => exact ih.trans (by rw [hFs]; exact Finset.subset_insert _ _)
  have hcard : ∀ n, (Fs n).card = n := by
    intro n
    induction n with
    | zero => rw [hF0]; rfl
    | succ n ih =>
      rw [hFs, Finset.card_insert_of_notMem, ih]
      intro h
      exact lt_irrefl _ (hn2 _ _ h)
  refine ⟨{x | ∃ n, x ∈ Fs n}, ?_, k, ?_⟩
  · intro hfin
    obtain ⟨T, hT⟩ := hfin.exists_finset
    have hle : (Fs (T.card + 1)).card ≤ T.card := Finset.card_le_card (by
      intro x hx
      exact (hT x).mpr ⟨_, hx⟩)
    rw [hcard] at hle
    omega
  · intro x hx y hy hxy
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    exact hgood (max n m) x (hmono _ _ (le_max_left _ _) hn) y (hmono _ _ (le_max_right _ _) hm) hxy

theorem mono_ncard {c : ℕ} (col : Sym2 ℕ → Fin c) :
    ∃ S : Set ℕ, S.Infinite ∧
      ({k | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ col s(x, y) = k} : Set (Fin c)).ncard = 1 := by
  obtain ⟨S, hS, k, hk⟩ := ramsey col
  refine ⟨S, hS, ?_⟩
  have : ({k | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ col s(x, y) = k} : Set (Fin c)) = {k} := by
    ext j
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      exact hk x hx y hy hxy
    · rintro rfl
      obtain ⟨x, hx, y, hy, hxy⟩ := hS.nontrivial
      exact ⟨x, hx, y, hy, hxy, hk x hx y hy hxy⟩
  rw [this, Set.ncard_singleton]

end ExactColRamsey

theorem OMA.solution : OMA.R_opg_exact_colorings_of_graphs_R1.H1 := by
  intro c _ col _
  exact ExactColRamsey.mono_ncard col
