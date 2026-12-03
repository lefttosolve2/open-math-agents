import OMAStatements.S_mo_326332
import Mathlib

theorem OMA.step326332 {P : Type} [SemilatticeInf P] (F : Set P) (k : ℕ)
    (hk : ∀ x ∈ F, ∃ s : Finset P, (s : Set P) = Set.Iic x ∧ s.card ≤ k)
    (S : {S : Set P // S ⊆ F ∧ S.Infinite}) :
    ∃ (x r : P) (S' : {S : Set P // S ⊆ F ∧ S.Infinite}),
      x ∈ S.1 ∧ S'.1 ⊆ S.1 ∧ x ∉ S'.1 ∧ ∀ y ∈ S'.1, x ⊓ y = r := by
  obtain ⟨x, hx⟩ := S.2.2.nonempty
  obtain ⟨s, hs, -⟩ := hk x (S.2.1 hx)
  have hinf : (S.1 \ {x}).Infinite := S.2.2.diff (Set.finite_singleton x)
  haveI : Infinite ↥(S.1 \ {x}) := hinf.to_subtype
  haveI : Finite ↥(s : Set P) := s.finite_toSet.to_subtype
  obtain ⟨g, hg⟩ : ∃ g : ↥(S.1 \ {x}) → ↥(s : Set P), ∀ y, (g y).1 = x ⊓ y.1 :=
    ⟨fun y => ⟨x ⊓ y.1, by rw [hs]; exact inf_le_left⟩, fun y => rfl⟩
  obtain ⟨ρ, hfib⟩ := Finite.exists_infinite_fiber g
  have hfib' : (g ⁻¹' {ρ}).Infinite := Set.infinite_coe_iff.1 hfib
  refine ⟨x, ρ.1, ⟨Subtype.val '' (g ⁻¹' {ρ}), ?_, ?_⟩, hx, ?_, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact S.2.1 y.2.1
  · exact hfib'.image Subtype.val_injective.injOn
  · rintro _ ⟨y, -, rfl⟩
    exact y.2.1
  · rintro ⟨y, -, hy⟩
    exact y.2.2 hy
  · rintro _ ⟨y, hy, rfl⟩
    have h1 : g y = ρ := hy
    rw [← hg y, h1]

theorem OMA.solution : type_of% @OMA.S_mo_326332.main := by
  intro P _ F k hF hk
  choose xf rf nf h1 h2 h3 h4 using OMA.step326332 F k hk
  obtain ⟨Sq, hSq0, hSq⟩ : ∃ Sq : ℕ → {S : Set P // S ⊆ F ∧ S.Infinite},
      Sq 0 = ⟨F, subset_rfl, hF⟩ ∧ ∀ n, Sq (n + 1) = nf (Sq n) :=
    ⟨fun n => nf^[n] ⟨F, subset_rfl, hF⟩, rfl, fun n => Function.iterate_succ_apply' nf n _⟩
  have hsub : ∀ i j, i ≤ j → (Sq j).1 ⊆ (Sq i).1 := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact subset_rfl
    | succ j _ ih =>
      rw [hSq j]
      exact (h2 (Sq j)).trans ih
  have hxmem : ∀ i, xf (Sq i) ∈ (Sq i).1 := fun i => h1 (Sq i)
  have key : ∀ i j, i < j → xf (Sq i) ⊓ xf (Sq j) = rf (Sq i) ∧ xf (Sq j) ≠ xf (Sq i) := by
    intro i j hij
    have hmem : xf (Sq j) ∈ (nf (Sq i)).1 := by
      rw [← hSq i]
      exact hsub (i + 1) j hij (hxmem j)
    exact ⟨h4 (Sq i) _ hmem, fun heq => h3 (Sq i) (heq ▸ hmem)⟩
  have hbound : ∀ m i, i ≤ m → rf (Sq i) ≤ xf (Sq m) := by
    intro m i him
    rcases Nat.lt_or_eq_of_le him with hlt | heq
    · rw [← (key i m hlt).1]
      exact inf_le_right
    · rw [heq, ← (key m (m + 1) (Nat.lt_succ_self m)).1]
      exact inf_le_left
  have hfin : (Set.range fun n => rf (Sq n)).Finite := by
    by_contra hinf
    obtain ⟨t, ht, hcard⟩ := (Set.not_finite.1 hinf).exists_subset_card_eq (k + 1)
    choose idx hidx using fun (p : P) (hp : p ∈ t) => ht hp
    obtain ⟨m, hm⟩ : ∃ m, ∀ (p : P) (hp : p ∈ t), idx p hp ≤ m :=
      ⟨t.attach.sup (fun p => idx p.1 p.2), fun p hp =>
        Finset.le_sup (f := fun p : {p // p ∈ t} => idx p.1 p.2) (Finset.mem_attach t ⟨p, hp⟩)⟩
    obtain ⟨s, hs, hsk⟩ := hk (xf (Sq m)) ((Sq m).2.1 (hxmem m))
    have hts : t ⊆ s := by
      intro p hp
      have h5 : p ∈ (s : Set P) := by
        rw [hs, ← hidx p hp]
        exact hbound m _ (hm p hp)
      exact h5
    have h6 := Finset.card_le_card hts
    omega
  haveI : Finite ↥(Set.range fun n => rf (Sq n)) := hfin.to_subtype
  obtain ⟨ρ, hρ⟩ := Finite.exists_infinite_fiber
    (fun n : ℕ => (⟨rf (Sq n), n, rfl⟩ : ↥(Set.range fun n => rf (Sq n))))
  have hI := Set.infinite_coe_iff.1 hρ
  have hval : ∀ i, i ∈ ((fun n : ℕ => (⟨rf (Sq n), n, rfl⟩ : ↥(Set.range fun n => rf (Sq n))))
      ⁻¹' {ρ}) → rf (Sq i) = ρ.1 := fun i hi => congrArg Subtype.val hi
  have hinj : Function.Injective (fun i => xf (Sq i)) := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij.symm (key i j h).2
    · exact h
    · exact absurd hij (key j i h).2
  refine ⟨(fun i => xf (Sq i)) '' ((fun n : ℕ =>
      (⟨rf (Sq n), n, rfl⟩ : ↥(Set.range fun n => rf (Sq n)))) ⁻¹' {ρ}), ?_, ?_, ρ.1, ?_⟩
  · rintro _ ⟨i, -, rfl⟩
    exact (Sq i).2.1 (hxmem i)
  · exact hI.image hinj.injOn
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
    rcases lt_trichotomy i j with h | h | h
    · show xf (Sq i) ⊓ xf (Sq j) = ρ.1
      rw [(key i j h).1, hval i hi]
    · exact absurd (by rw [h]) hne
    · show xf (Sq i) ⊓ xf (Sq j) = ρ.1
      rw [inf_comm, (key j i h).1, hval j hj]
