import OMAReductions.R_opg_exact_colorings_of_graphs_R1
import Mathlib

namespace ExactColTwo

open Filter

theorem ramseyG {α : Type} [Finite α] (col : Sym2 ℕ → α) :
    ∃ S : Set ℕ, S.Infinite ∧ ∃ k : α, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col s(x, y) = k := by
  classical
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have h1 : ∀ x : ℕ, ∃ k : α, ∀ᶠ y in (U : Filter ℕ), col s(x, y) = k := by
    intro x
    exact Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun y => ⟨_, rfl⟩)
  choose g hg using h1
  obtain ⟨k, hk⟩ : ∃ k : α, ∀ᶠ x in (U : Filter ℕ), g x = k :=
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


theorem ncard_two {c : ℕ} (col : Sym2 ℕ → Fin c) (S : Set ℕ) (k a : Fin c) (hne : k ≠ a)
    (hsub : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col s(x, y) = k ∨ col s(x, y) = a)
    (hk : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ col s(x, y) = k)
    (ha : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ col s(x, y) = a) :
    ({j | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ col s(x, y) = j} : Set (Fin c)).ncard = 2 := by
  have : ({j | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ col s(x, y) = j} : Set (Fin c)) = {k, a} := by
    ext j
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      exact hsub x hx y hy hxy
    · rintro (rfl | rfl)
      · exact hk
      · exact ha
  rw [this, Set.ncard_pair hne]

theorem one_extra {c : ℕ} (col : Sym2 ℕ → Fin c) (S : Set ℕ) (hS : S.Infinite) (k a : Fin c)
    (u : ℕ) (hu : u ∉ S) (hne : k ≠ a)
    (h1 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col s(x, y) = k)
    (h2 : ∀ x ∈ S, col s(u, x) = a) :
    ∃ T : Set ℕ, T.Infinite ∧
      ({j | ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ col s(x, y) = j} : Set (Fin c)).ncard = 2 := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hS.nontrivial
  refine ⟨insert u S, hS.mono (Set.subset_insert _ _), ncard_two col _ k a hne ?_ ?_ ?_⟩
  · intro x hx y hy hxy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact Or.inr (h2 y hy)
    · right; rw [Sym2.eq_swap]; exact h2 x hx
    · exact Or.inl (h1 x hx y hy hxy)
  · exact ⟨p, Or.inr hp, q, Or.inr hq, hpq, h1 p hp q hq hpq⟩
  · exact ⟨u, Or.inl rfl, p, Or.inr hp, fun h => hu (h ▸ hp), h2 p hp⟩

theorem two_extra {c : ℕ} (col : Sym2 ℕ → Fin c) (S : Set ℕ) (hS : S.Infinite) (k : Fin c)
    (u v : ℕ) (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) (hne : k ≠ col s(u, v))
    (h1 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col s(x, y) = k)
    (h2 : ∀ x ∈ S, col s(u, x) = k) (h3 : ∀ x ∈ S, col s(v, x) = k) :
    ∃ T : Set ℕ, T.Infinite ∧
      ({j | ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ col s(x, y) = j} : Set (Fin c)).ncard = 2 := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hS.nontrivial
  refine ⟨insert u (insert v S),
    hS.mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _)),
    ncard_two col _ k (col s(u, v)) hne ?_ ?_ ?_⟩
  · intro x hx y hy hxy
    rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
    · exact absurd rfl hxy
    · exact Or.inr rfl
    · exact Or.inl (h2 y hy)
    · right; rw [Sym2.eq_swap]
    · exact absurd rfl hxy
    · exact Or.inl (h3 y hy)
    · left; rw [Sym2.eq_swap]; exact h2 x hx
    · left; rw [Sym2.eq_swap]; exact h3 x hx
    · exact Or.inl (h1 x hx y hy hxy)
  · exact ⟨p, Or.inr (Or.inr hp), q, Or.inr (Or.inr hq), hpq, h1 p hp q hq hpq⟩
  · exact ⟨u, Or.inl rfl, v, Or.inr (Or.inl rfl), huv, rfl⟩

theorem extend {c : ℕ} (col : Sym2 ℕ → Fin c) (S : Set ℕ) (hS : S.Infinite) (k a b : Fin c)
    (u v : ℕ) (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) (hne : k ≠ col s(u, v))
    (h1 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col s(x, y) = k)
    (h2 : ∀ x ∈ S, col s(u, x) = a) (h3 : ∀ x ∈ S, col s(v, x) = b) :
    ∃ T : Set ℕ, T.Infinite ∧
      ({j | ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ col s(x, y) = j} : Set (Fin c)).ncard = 2 := by
  by_cases ha : k = a
  · by_cases hb : k = b
    · subst ha; subst hb
      exact two_extra col S hS k u v hu hv huv hne h1 h2 h3
    · exact one_extra col S hS k b v hv hb h1 h3
  · exact one_extra col S hS k a u hu ha h1 h2

theorem main {c : ℕ} (col : Sym2 ℕ → Fin c) (u1 v1 u2 v2 : ℕ) (h1 : u1 ≠ v1) (h2 : u2 ≠ v2)
    (hne : col s(u1, v1) ≠ col s(u2, v2)) :
    ∃ T : Set ℕ, T.Infinite ∧
      ({j | ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ col s(x, y) = j} : Set (Fin c)).ncard = 2 := by
  classical
  let mn : Sym2 ℕ → ℕ := Sym2.lift ⟨fun x y => min x y, fun x y => min_comm x y⟩
  have hmn : ∀ x y, x < y → mn s(x, y) = x := fun x y h => min_eq_left h.le
  let col' : Sym2 ℕ → Fin c × (Fin c × Fin c) × (Fin c × Fin c) := fun p =>
    (col p, (col s(u1, mn p), col s(v1, mn p)), (col s(u2, mn p), col s(v2, mn p)))
  obtain ⟨S, hS, K, hK⟩ := ramseyG col'
  let F : Finset ℕ := {u1, v1, u2, v2}
  have hS' : (S \ (F : Set ℕ)).Infinite := hS.sdiff F.finite_toSet
  have hmem : ∀ x ∈ S \ (F : Set ℕ), x ≠ u1 ∧ x ≠ v1 ∧ x ≠ u2 ∧ x ≠ v2 := by
    intro x hx
    have hx2 : x ∉ F := fun h => hx.2 (Finset.mem_coe.mpr h)
    simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or] at hx2
    exact hx2
  have hpair : ∀ x ∈ S \ (F : Set ℕ), ∀ y ∈ S \ (F : Set ℕ), x ≠ y → col s(x, y) = K.1 :=
    fun x hx y hy hxy => congrArg Prod.fst (hK x hx.1 y hy.1 hxy)
  have hstar : ∀ x ∈ S \ (F : Set ℕ), col' s(x, x) = col' s(x, x) ∧
      col s(u1, x) = K.2.1.1 ∧ col s(v1, x) = K.2.1.2 ∧
      col s(u2, x) = K.2.2.1 ∧ col s(v2, x) = K.2.2.2 := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hS.exists_gt x
    have h := hK x hx.1 y hy hxy.ne
    have hm := hmn x y hxy
    have e1 : col s(u1, mn s(x, y)) = K.2.1.1 := congrArg (fun t => t.2.1.1) h
    have e2 : col s(v1, mn s(x, y)) = K.2.1.2 := congrArg (fun t => t.2.1.2) h
    have e3 : col s(u2, mn s(x, y)) = K.2.2.1 := congrArg (fun t => t.2.2.1) h
    have e4 : col s(v2, mn s(x, y)) = K.2.2.2 := congrArg (fun t => t.2.2.2) h
    rw [hm] at e1 e2 e3 e4
    exact ⟨rfl, e1, e2, e3, e4⟩
  by_cases hk : K.1 = col s(u1, v1)
  · exact extend col _ hS' K.1 K.2.2.1 K.2.2.2 u2 v2
      (fun h => (hmem _ h).2.2.1 rfl) (fun h => (hmem _ h).2.2.2 rfl) h2
      (fun h => hne (hk.symm.trans h)) hpair
      (fun x hx => (hstar x hx).2.2.2.1) (fun x hx => (hstar x hx).2.2.2.2)
  · exact extend col _ hS' K.1 K.2.1.1 K.2.1.2 u1 v1
      (fun h => (hmem _ h).1 rfl) (fun h => (hmem _ h).2.1 rfl) h1
      hk hpair
      (fun x hx => (hstar x hx).2.1) (fun x hx => (hstar x hx).2.2.1)

theorem final {c : ℕ} (hc : 2 ≤ c) (col : Sym2 ℕ → Fin c)
    (hex : ({k | ∃ x ∈ (Set.univ : Set ℕ), ∃ y ∈ (Set.univ : Set ℕ), x ≠ y ∧ col s(x, y) = k}
      : Set (Fin c)) = Set.univ) :
    ∃ T : Set ℕ, T.Infinite ∧
      ({j | ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ col s(x, y) = j} : Set (Fin c)).ncard = 2 := by
  have m0 : (⟨0, by omega⟩ : Fin c) ∈ ({k | ∃ x ∈ (Set.univ : Set ℕ), ∃ y ∈ (Set.univ : Set ℕ),
      x ≠ y ∧ col s(x, y) = k} : Set (Fin c)) := by rw [hex]; trivial
  have m1 : (⟨1, by omega⟩ : Fin c) ∈ ({k | ∃ x ∈ (Set.univ : Set ℕ), ∃ y ∈ (Set.univ : Set ℕ),
      x ≠ y ∧ col s(x, y) = k} : Set (Fin c)) := by rw [hex]; trivial
  obtain ⟨u1, -, v1, -, h1, e1⟩ := m0
  obtain ⟨u2, -, v2, -, h2, e2⟩ := m1
  refine main col u1 v1 u2 v2 h1 h2 ?_
  rw [e1, e2]
  intro h
  have := congrArg Fin.val h
  simp at this

end ExactColTwo

theorem OMA.solution : OMA.R_opg_exact_colorings_of_graphs_R1.H2 := by
  intro c hc col hex
  exact ExactColTwo.final hc col hex
