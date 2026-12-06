import OMAReductions.R_wp_is_every_finitely_presented_periodic_group_finite_R1

private lemma no_empty_relators (n : ℕ) (hn : 0 < n)
    (s : Set (FreeGroup (Fin n))) (hs : s = ∅) :
    ¬ IsMulTorsion (PresentedGroup s) := by
  subst s
  intro ht
  let j : Fin n := ⟨0, hn⟩
  let q : PresentedGroup (∅ : Set (FreeGroup (Fin n))) →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd 1) (by simp)
  let x : PresentedGroup (∅ : Set (FreeGroup (Fin n))) := PresentedGroup.of j
  have hq : q x = Multiplicative.ofAdd 1 := by
    change PresentedGroup.toGroup _ (PresentedGroup.of j) = _
    exact PresentedGroup.toGroup.of _
  obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht x)
  have he := congrArg q hpow
  rw [map_pow, map_one, hq] at he
  have hz : (k : ℤ) = 0 := by
    simpa using congrArg Multiplicative.toAdd he
  omega

theorem OMA.solution : OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1.H1 := by
  classical
  intro h n s hs ht
  by_cases hn : 2 ≤ n
  · let r := hs.toFinset
    have hr : (r : Set (FreeGroup (Fin n))) = s := hs.coe_toFinset
    have hrn : r.Nonempty := by
      by_contra he
      have hre := Finset.not_nonempty_iff_eq_empty.mp he
      exact no_empty_relators n (by omega) s (by rw [← hr, hre, Finset.coe_empty]) ht
    rw [← hr] at ht ⊢
    exact h n r hn hrn ht
  · have casesN : n = 0 ∨ n = 1 := by omega
    rcases casesN with rfl | rfl
    · have htrivial (x : PresentedGroup s) : x = 1 := by
        have hx := PresentedGroup.generated_by s (⊥ : Subgroup (PresentedGroup s))
          (fun j => Fin.elim0 j) x
        exact Subgroup.mem_bot.mp hx
      letI : Subsingleton (PresentedGroup s) := ⟨fun x y => (htrivial x).trans (htrivial y).symm⟩
      infer_instance
    · let g : PresentedGroup s := PresentedGroup.of (0 : Fin 1)
      have hg (x : PresentedGroup s) : x ∈ Subgroup.zpowers g := by
        apply PresentedGroup.generated_by s
        intro j
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        exact Subgroup.mem_zpowers g
      letI : Finite (Subgroup.zpowers g) := Finite.of_equiv _ (finEquivZPowers (ht g))
      exact Finite.of_surjective (fun x : Subgroup.zpowers g => (x : PresentedGroup s))
        (fun x => ⟨⟨x, hg x⟩, rfl⟩)
