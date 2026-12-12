import OMAStatements.S_mo_390413
import Mathlib

/-!
# Proof of mo-390413

Proves `Odd (T m)` by pairing distinct-difference perfect pairings of `Fin (2 * m)`
under the reflection involution `i ↦ 2 * m - 1 - i` and showing that
`{(i, 2 * m - 1 - i) | i < m}` is its unique fixed point.
-/

namespace OMA.P_mo_390413

open OMA.S_mo_390413

private lemma even_card_of_involution {α : Type*} [DecidableEq α]
    (f : α → α) : ∀ (n : ℕ) (S : Finset α), S.card = n →
    (∀ x ∈ S, f x ∈ S ∧ f (f x) = x ∧ f x ≠ x) → Even S.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro S hcard hinv
      rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      · obtain ⟨hfx_mem, hffx, hfx_ne⟩ := hinv x hx
        let S' := (S.erase x).erase (f x)
        have hfx_mem' : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hfx_ne, hfx_mem⟩
        have hS' : S'.card + 2 = S.card := by
          have h1 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
          have h2 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hfx_mem'
          omega
        have hlt : S'.card < n := by omega
        have hinv' : ∀ y ∈ S', f y ∈ S' ∧ f (f y) = y ∧ f y ≠ y := by
          intro y hy
          have hy1 : y ≠ f x := (Finset.mem_erase.mp hy).1
          have hy2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          have hyS : y ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
          obtain ⟨hfyS, hffy, hfy_ne⟩ := hinv y hyS
          refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hfyS⟩⟩, hffy, hfy_ne⟩
          · intro h; exact hy2 (by rw [← hffy, h, hffx])
          · intro h; exact hy1 (by rw [← hffy, h])
        have hev := ih S'.card hlt S' rfl hinv'
        rw [← hS']
        exact hev.add ⟨1, rfl⟩

private def reflPerm (m : ℕ) : Equiv.Perm (Fin (2 * m)) where
  toFun i := ⟨2 * m - 1 - i.1, by omega⟩
  invFun i := ⟨2 * m - 1 - i.1, by omega⟩
  left_inv i := by ext; simp; omega
  right_inv i := by ext; simp; omega

private lemma reflPerm_self {m : ℕ} (i : Fin (2 * m)) :
    reflPerm m (reflPerm m i) = i :=
  (reflPerm m).left_inv i

private lemma reflPerm_ne {m : ℕ} (i : Fin (2 * m)) : reflPerm m i ≠ i := by
  intro h
  have := congrArg Fin.val h
  dsimp [reflPerm] at this
  omega

private lemma pairDiff_reflPerm (m : ℕ) (p : Sym2 (Fin (2 * m))) :
    pairDiff (2 * m) (Sym2.map (reflPerm m) p) = pairDiff (2 * m) p := by
  induction p using Sym2.ind with
  | _ a b =>
      simp only [Sym2.map_mk, pairDiff, Sym2.lift_mk]
      dsimp [reflPerm]
      omega

private def reflSet (m : ℕ) (M : Finset (Sym2 (Fin (2 * m)))) :
    Finset (Sym2 (Fin (2 * m))) :=
  M.image (Sym2.map (reflPerm m))

private lemma reflSet_invol (m : ℕ) (M : Finset (Sym2 (Fin (2 * m)))) :
    reflSet m (reflSet m M) = M := by
  unfold reflSet
  rw [Finset.image_image]
  have hcomp : Sym2.map (reflPerm m) ∘ Sym2.map (reflPerm m) = id := by
    ext p
    induction p using Sym2.ind with
    | _ a b => simp [reflPerm_self]
  rw [hcomp, Finset.image_id]

private lemma reflSet_valid {m : ℕ} {M : Finset (Sym2 (Fin (2 * m)))}
    (hM : IsDistinctDiffPairing (2 * m) M) :
    IsDistinctDiffPairing (2 * m) (reflSet m M) := by
  rcases hM with ⟨hdiag, hcov, hdiff⟩
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    induction p using Sym2.ind with
    | _ a b =>
        have hne : a ≠ b := by
          intro hab; subst hab; exact hdiag s(a, a) hp rfl
        simp only [Sym2.map_mk, Sym2.mk_isDiag_iff]
        exact fun h => hne ((reflPerm m).injective h)
  · intro x
    obtain ⟨p, ⟨hpM, hxp⟩, huniq⟩ := hcov (reflPerm m x)
    refine ⟨Sym2.map (reflPerm m) p, ⟨Finset.mem_image_of_mem _ hpM, ?_⟩, ?_⟩
    · rw [← reflPerm_self x]
      exact Sym2.mem_map.mpr ⟨reflPerm m x, hxp, rfl⟩
    · intro q ⟨hqmem, hxq⟩
      rcases Finset.mem_image.mp hqmem with ⟨p', hp'M, rfl⟩
      rcases Sym2.mem_map.mp hxq with ⟨y, hyp', hyx⟩
      have hy : y = reflPerm m x := by rw [← hyx, reflPerm_self]
      subst hy
      rw [huniq p' ⟨hp'M, hyp'⟩]
  · intro q₁ hq₁ q₂ hq₂ hne
    rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, rfl⟩
    have hpne : p₁ ≠ p₂ := fun h => hne (by rw [h])
    rw [pairDiff_reflPerm, pairDiff_reflPerm]
    exact hdiff p₁ hp₁ p₂ hp₂ hpne

private def M0 (m : ℕ) : Finset (Sym2 (Fin (2 * m))) :=
  Finset.univ.image fun i : Fin m =>
    s(⟨i.1, by omega⟩, reflPerm m ⟨i.1, by omega⟩)

private lemma M0_valid (m : ℕ) : IsDistinctDiffPairing (2 * m) (M0 m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    rw [Sym2.mk_isDiag_iff]
    exact (reflPerm_ne _).symm
  · intro x
    by_cases hx : x.1 < m
    · let i : Fin m := ⟨x.1, hx⟩
      refine ⟨s(⟨i.1, by omega⟩, reflPerm m ⟨i.1, by omega⟩),
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩, ?_⟩
      · exact Sym2.mem_iff.mpr (Or.inl (by ext; rfl))
      · intro q ⟨hqmem, hxq⟩
        rcases Finset.mem_image.mp hqmem with ⟨j, _, rfl⟩
        rcases Sym2.mem_iff.mp hxq with h | h
        · have hj : j = i := by ext; exact (congrArg Fin.val h).symm
          rw [hj]
        · exfalso
          have := congrArg Fin.val h
          dsimp [reflPerm] at this
          omega
    · let i : Fin m := ⟨2 * m - 1 - x.1, by omega⟩
      refine ⟨s(⟨i.1, by omega⟩, reflPerm m ⟨i.1, by omega⟩),
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩, ?_⟩
      · exact Sym2.mem_iff.mpr (Or.inr (by ext; dsimp [reflPerm, i]; omega))
      · intro q ⟨hqmem, hxq⟩
        rcases Finset.mem_image.mp hqmem with ⟨j, _, rfl⟩
        rcases Sym2.mem_iff.mp hxq with h | h
        · exfalso
          have hjlt : j.1 < m := j.isLt
          have hv := congrArg Fin.val h
          dsimp at hv
          omega
        · have hj : j = i := by
            ext
            have := congrArg Fin.val h
            dsimp [reflPerm, i] at this ⊢
            omega
          rw [hj]
  · intro p hp q hq hne
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h => hne (by rw [h])
    have hilt : i.1 < m := i.isLt
    have hjlt : j.1 < m := j.isLt
    simp only [pairDiff, Sym2.lift_mk]
    intro heq
    dsimp [reflPerm] at heq
    apply hij
    ext
    omega

private lemma M0_fixed (m : ℕ) : reflSet m (M0 m) = M0 m := by
  ext p
  simp only [reflSet, M0, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, ⟨i, rfl⟩, rfl⟩
    refine ⟨i, ?_⟩
    simp only [Sym2.map_mk, reflPerm_self, Sym2.eq_swap]
  · rintro ⟨i, rfl⟩
    refine ⟨s(⟨i.1, by omega⟩, reflPerm m ⟨i.1, by omega⟩), ⟨i, rfl⟩, ?_⟩
    simp only [Sym2.map_mk, reflPerm_self, Sym2.eq_swap]

private lemma fixed_eq_M0 {m : ℕ} {M : Finset (Sym2 (Fin (2 * m)))}
    (hM : IsDistinctDiffPairing (2 * m) M) (hfix : reflSet m M = M) :
    M = M0 m := by
  have hsub : ∀ p ∈ M, ∃ a : Fin (2 * m), p = s(a, reflPerm m a) := by
    intro p hp
    have hmp : Sym2.map (reflPerm m) p ∈ M := by
      rw [← hfix]
      exact Finset.mem_image_of_mem _ hp
    have hpeq : Sym2.map (reflPerm m) p = p := by
      by_contra hne
      exact hM.2.2 _ hmp _ hp hne (pairDiff_reflPerm m p)
    induction p using Sym2.ind with
    | _ a b =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at hpeq
        rcases hpeq with ⟨ha, _⟩ | ⟨ha, _⟩
        · exfalso; exact reflPerm_ne a ha
        · exact ⟨a, by rw [ha]⟩
  ext p
  constructor
  · intro hp
    obtain ⟨a, rfl⟩ := hsub p hp
    by_cases ha : a.1 < m
    · exact Finset.mem_image.mpr ⟨⟨a.1, ha⟩, Finset.mem_univ _, rfl⟩
    · refine Finset.mem_image.mpr ⟨⟨(reflPerm m a).1, ?_⟩, Finset.mem_univ _, ?_⟩
      · dsimp [reflPerm]; omega
      · simp only [Fin.eta, reflPerm_self, Sym2.eq_swap]
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    obtain ⟨p', ⟨hp'M, hap'⟩, _⟩ := hM.2.1 ⟨i.1, by omega⟩
    obtain ⟨b, rfl⟩ := hsub p' hp'M
    rcases Sym2.mem_iff.mp hap' with h | h
    · rw [h]; exact hp'M
    · have h1 : reflPerm m ⟨i.1, by omega⟩ = b := by rw [h, reflPerm_self]
      rw [← h, ← h1, Sym2.eq_swap] at hp'M
      exact hp'M

theorem main_proof : ∀ m : ℕ, Odd (T m) := by
  classical
  intro m
  let S := Finset.univ.filter (fun M : Finset (Sym2 (Fin (2 * m))) => IsDistinctDiffPairing (2 * m) M)
  have hT : T m = S.card := rfl
  rw [hT]
  have hM0 : M0 m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, M0_valid m⟩
  have hcard : S.card = (S.erase (M0 m)).card + 1 := (Finset.card_erase_add_one hM0).symm
  rw [hcard]
  have hev : Even (S.erase (M0 m)).card := by
    refine even_card_of_involution (reflSet m) _ _ rfl ?_
    intro M hM
    have hne : M ≠ M0 m := (Finset.mem_erase.mp hM).1
    have hMS : M ∈ S := (Finset.mem_erase.mp hM).2
    have hval : IsDistinctDiffPairing (2 * m) M := (Finset.mem_filter.mp hMS).2
    refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, reflSet_valid hval⟩⟩,
      reflSet_invol m M, ?_⟩
    · intro heq
      apply hne
      calc M = reflSet m (reflSet m M) := (reflSet_invol m M).symm
        _ = reflSet m (M0 m) := by rw [heq]
        _ = M0 m := M0_fixed m
    · intro hfix
      exact hne (fixed_eq_M0 hval hfix)
  rcases hev with ⟨k, hk⟩
  exact ⟨k, by omega⟩

end OMA.P_mo_390413

theorem OMA.solution : type_of% @OMA.S_mo_390413.main := OMA.P_mo_390413.main_proof
