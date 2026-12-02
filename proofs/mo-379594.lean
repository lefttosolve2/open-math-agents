import OMAStatements.S_mo_379594
import Mathlib

namespace OMA.P_mo_379594

/-- The points extending `y` below `n` and with value at least `k` at `n`. -/
def Cset (y : ℕ → ℕ) (n k : ℕ) : Set (ℕ → ℕ) := {x | (∀ i < n, x i = y i) ∧ k ≤ x n}

/-- The unions of complements of the sets `Cset y n k`. -/
def Afam : Set (Set (ℕ → ℕ)) :=
  {a | ∀ x ∈ a, ∃ y n k, x ∈ (Cset y n k)ᶜ ∧ (Cset y n k)ᶜ ⊆ a}

lemma B_mem (y : ℕ → ℕ) (n k : ℕ) : (Cset y n k)ᶜ ∈ Afam :=
  fun _ hx => ⟨y, n, k, hx, subset_rfl⟩

lemma range_cover (y : ℕ → ℕ) (n : ℕ) :
    OMA.S_mo_379594.IsCover Afam (Set.range fun k => (Cset y n k)ᶜ) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩; exact B_mem y n k
  · refine Set.eq_univ_iff_forall.mpr fun x => ?_
    refine ⟨(Cset y n (x n + 1))ᶜ, ⟨x n + 1, rfl⟩, ?_⟩
    intro hx
    have := hx.2
    omega

open Classical in
/-- A value at coordinate `n` that keeps the point outside all members of `W`. -/
noncomputable def phi (y : ℕ → ℕ) (n : ℕ) (W : Set (Set (ℕ → ℕ))) : ℕ :=
  if h : ∃ m, ∀ S ∈ W, Function.update y n m ∉ S then Classical.choose h else 0

lemma phi_spec (y : ℕ → ℕ) (n : ℕ) (W : Set (Set (ℕ → ℕ)))
    (h : ∃ m, ∀ S ∈ W, Function.update y n m ∉ S) :
    ∀ S ∈ W, Function.update y n (phi y n W) ∉ S := by
  unfold phi
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- One inning: extend the branch by the value forced by the answer `W` of TWO. -/
noncomputable def step (s : (ℕ → ℕ) × ℕ) (W : Set (Set (ℕ → ℕ))) : (ℕ → ℕ) × ℕ :=
  (Function.update s.1 s.2 (phi s.1 s.2 W), s.2 + 1)

/-- The branch built from the list of answers of TWO. -/
noncomputable def st (l : List (Set (Set (ℕ → ℕ)))) : (ℕ → ℕ) × ℕ :=
  l.foldl step (fun _ => 0, 0)

lemma one_wins : OMA.S_mo_379594.OneWins Afam := by
  refine ⟨fun l => Set.range fun k => (Cset (st l).1 (st l).2 k)ᶜ, fun l => range_cover _ _, ?_⟩
  intro V hV
  have hsucc : ∀ n, st ((List.range (n + 1)).map V) = step (st ((List.range n).map V)) (V n) := by
    intro n
    simp [st, List.range_succ, List.foldl_append]
  have hsnd : ∀ n, (st ((List.range n).map V)).2 = n := by
    intro n
    induction n with
    | zero => simp [st]
    | succ n ih => rw [hsucc]; simp [step, ih]
  have hagree : ∀ n, ∀ i < n,
      (st ((List.range n).map V)).1 i = (st ((List.range (i + 1)).map V)).1 i := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · rw [hsucc]
        simp only [step, hsnd]
        rw [Function.update_of_ne (by omega)]
        exact ih i h
      · subst h; rfl
  intro huniv
  have hxmem : (fun n => (st ((List.range (n + 1)).map V)).1 n) ∈ ⋃₀ (⋃ n, V n) :=
    huniv ▸ Set.mem_univ _
  obtain ⟨S, hS, hxS⟩ := hxmem
  obtain ⟨n, hSn⟩ := Set.mem_iUnion.mp hS
  have hex : ∃ m, ∀ S ∈ V n, Function.update (st ((List.range n).map V)).1 n m ∉ S := by
    have : ∀ S ∈ V n, ∀ᶠ m in Filter.atTop,
        Function.update (st ((List.range n).map V)).1 n m ∉ S := by
      intro S hS
      obtain ⟨k, rfl⟩ := (hV n).1 hS
      filter_upwards [Filter.eventually_ge_atTop k] with m hm
      simp only [hsnd, Set.mem_compl_iff, not_not]
      exact ⟨fun i hi => Function.update_of_ne (by omega) _ _, by simpa using hm⟩
    exact ((Filter.eventually_all_finite (hV n).2).mpr this).exists
  have hxn : (st ((List.range (n + 1)).map V)).1 n
      = phi (st ((List.range n).map V)).1 n (V n) := by
    rw [hsucc]
    simp only [step, hsnd, Function.update_self]
  have hspec := phi_spec _ _ _ hex S hSn
  rw [← hxn] at hspec
  obtain ⟨k, rfl⟩ := (hV n).1 hSn
  simp only [hsnd, Set.mem_compl_iff, not_not] at hspec
  apply hxS
  simp only [hsnd]
  refine ⟨fun i hi => (hagree n i hi).symm, ?_⟩
  simpa using hspec.2

lemma struct (U : Set (Set (ℕ → ℕ))) (hU : OMA.S_mo_379594.IsCover Afam U)
    (hbad : ¬ ∃ F, F ⊆ U ∧ F.Finite ∧ ⋃₀ F = Set.univ) :
    ∃ (p : ℕ → ℕ) (N : ℕ), ∀ m, ∃ y k, m ≤ k ∧ (∀ i < N, y i = p i) ∧
      ∃ a ∈ U, (Cset y N k)ᶜ ⊆ a := by
  by_contra hneg
  push Not at hneg
  have hpair : ∀ y n k y' n' k', (∃ a ∈ U, (Cset y n k)ᶜ ⊆ a) →
      (∃ a ∈ U, (Cset y' n' k')ᶜ ⊆ a) → ∃ w, w ∈ Cset y n k ∧ w ∈ Cset y' n' k' := by
    rintro y n k y' n' k' ⟨a, ha, hsub⟩ ⟨a', ha', hsub'⟩
    by_contra hno
    push Not at hno
    apply hbad
    refine ⟨{a, a'}, ?_, Set.toFinite _, ?_⟩
    · rintro s (rfl | rfl) <;> assumption
    · refine Set.eq_univ_iff_forall.mpr fun w => ?_
      by_cases hw : w ∈ Cset y n k
      · exact ⟨a', by simp, hsub' (hno w hw)⟩
      · exact ⟨a, by simp, hsub hw⟩
  have hall : ∀ x : ℕ → ℕ, ∃ y n k, (∃ a ∈ U, (Cset y n k)ᶜ ⊆ a) ∧ x ∉ Cset y n k := by
    intro x
    have hx : x ∈ ⋃₀ U := hU.2 ▸ Set.mem_univ x
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨y, n, k, hxB, hsub⟩ := hU.1 ha x hxa
    exact ⟨y, n, k, ⟨a, ha, hsub⟩, hxB⟩
  by_cases hunb : ∀ N : ℕ, ∃ y n k, N < n ∧ ∃ a ∈ U, (Cset y n k)ᶜ ⊆ a
  · choose Y Nn K hlt hD using hunb
    obtain ⟨y, n, k, hDy, hb⟩ := hall (fun i => Y i i)
    apply hb
    refine ⟨fun i hi => ?_, ?_⟩
    · obtain ⟨w, hw1, hw2⟩ := hpair y n k (Y i) (Nn i) (K i) hDy (hD i)
      show Y i i = y i
      rw [← hw1.1 i hi, ← hw2.1 i (hlt i)]
    · obtain ⟨w, hw1, hw2⟩ := hpair y n k (Y n) (Nn n) (K n) hDy (hD n)
      show k ≤ Y n n
      rw [← hw2.1 n (hlt n)]; exact hw1.2
  · push Not at hunb
    obtain ⟨N, hN⟩ := hunb
    have hbound : ∀ y n k, (∃ a ∈ U, (Cset y n k)ᶜ ⊆ a) → n ≤ N := by
      rintro y n k ⟨a, ha, hs⟩
      by_contra h
      exact hN y n k (by omega) a ha hs
    classical
    obtain ⟨M, ⟨p, k0, hDp⟩, hle⟩ : ∃ M, (∃ y k, ∃ a ∈ U, (Cset y M k)ᶜ ⊆ a) ∧
        ∀ y n k, (∃ a ∈ U, (Cset y n k)ᶜ ⊆ a) → n ≤ M := by
      obtain ⟨y0, n0, k0, hD0, -⟩ := hall (fun _ => 0)
      refine ⟨Nat.findGreatest (fun n => ∃ y k, ∃ a ∈ U, (Cset y n k)ᶜ ⊆ a) N, ?_, ?_⟩
      · exact Nat.findGreatest_spec (P := fun n => ∃ y k, ∃ a ∈ U, (Cset y n k)ᶜ ⊆ a)
          (hbound y0 n0 k0 hD0) ⟨y0, k0, hD0⟩
      · intro y n k hD
        exact Nat.le_findGreatest (hbound y n k hD) ⟨y, k, hD⟩
    obtain ⟨m, hm⟩ := hneg p M
    obtain ⟨y, n, k, hDy, hz⟩ := hall (Function.update p M m)
    apply hz
    obtain ⟨w, hw1, hw2⟩ := hpair y n k p M k0 hDy hDp
    have hnM : n ≤ M := hle y n k hDy
    rcases Nat.lt_or_eq_of_le hnM with h | h
    · refine ⟨fun i hi => ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), ← hw2.1 i (by omega), hw1.1 i hi]
      · show k ≤ Function.update p M m n
        rw [Function.update_of_ne (by omega), ← hw2.1 n h]; exact hw1.2
    · subst h
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), ← hw2.1 i hi, hw1.1 i hi]
      · show k ≤ Function.update p n m n
        rw [Function.update_self]
        by_contra hk
        obtain ⟨a, ha, hs⟩ := hDy
        exact hm y k (by omega) (fun i hi => by rw [← hw1.1 i hi, hw2.1 i hi]) a ha hs

lemma sfin : OMA.S_mo_379594.SFin Afam := by
  intro U hU
  by_cases hfin : ∃ j, ∃ F, F ⊆ U j ∧ F.Finite ∧ ⋃₀ F = Set.univ
  · obtain ⟨j, F, hFU, hFf, hFc⟩ := hfin
    classical
    refine ⟨fun n => if n = j then F else ∅, fun n => ?_, ?_⟩
    · by_cases h : n = j
      · subst h; simpa using ⟨hFU, hFf⟩
      · simp [h]
    · refine Set.eq_univ_iff_forall.mpr fun x => ?_
      obtain ⟨a, ha, hxa⟩ : x ∈ ⋃₀ F := hFc ▸ Set.mem_univ x
      exact ⟨a, Set.mem_iUnion.mpr ⟨j, by simpa using ha⟩, hxa⟩
  · have hst := fun j => struct (U j) (hU j) (fun h => hfin ⟨j, h⟩)
    choose p N hpN using hst
    classical
    obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, (∃ z : ℕ → ℕ, ∀ j, ∀ i < N j, z i = p j i) →
        ∀ j, ∀ i < N j, b i = p j i := by
      by_cases h : ∃ z : ℕ → ℕ, ∀ j, ∀ i < N j, z i = p j i
      · exact ⟨Classical.choose h, fun _ => Classical.choose_spec h⟩
      · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
    have hsel := fun j => hpN j (j + b (N j) + 1)
    choose y k hk hy a haU hsub using hsel
    refine ⟨fun j => {a j}, fun j =>
      ⟨Set.singleton_subset_iff.mpr (haU j), Set.finite_singleton _⟩, ?_⟩
    refine Set.eq_univ_iff_forall.mpr fun z => ?_
    by_contra hz
    have hzC : ∀ j, z ∈ Cset (y j) (N j) (k j) := by
      intro j
      by_contra h
      exact hz ⟨a j, Set.mem_iUnion.mpr ⟨j, rfl⟩, hsub j h⟩
    have hb' := hb ⟨z, fun j i hi => by rw [(hzC j).1 i hi, hy j i hi]⟩
    by_cases hlt : ∃ j j', N j < N j'
    · obtain ⟨j, j', h⟩ := hlt
      have h1 : z (N j) = b (N j) := by
        rw [(hzC j').1 (N j) h, hy j' (N j) h, hb' j' (N j) h]
      have h2 := (hzC j).2
      have h3 := hk j
      omega
    · push Not at hlt
      have hN0 : ∀ j, N j = N 0 := fun j => le_antisymm (hlt 0 j) (hlt j 0)
      have h2 := (hzC (z (N 0))).2
      have h3 := hk (z (N 0))
      rw [hN0 (z (N 0))] at h2
      omega

end OMA.P_mo_379594

theorem OMA.solution : type_of% @OMA.S_mo_379594.main :=
  ⟨ℕ → ℕ, OMA.P_mo_379594.Afam, fun S hS x ⟨a, ha, hxa⟩ => by
    obtain ⟨y, n, k, h1, h2⟩ := hS ha x hxa
    exact ⟨y, n, k, h1, h2.trans (Set.subset_sUnion_of_mem ha)⟩,
    OMA.P_mo_379594.one_wins, OMA.P_mo_379594.sfin⟩
