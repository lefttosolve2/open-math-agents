import OMAStatements.S_mo_390413

open OMA.S_mo_390413

namespace OMA.S_mo_390413.Proof

private lemma even_card_of_fp_free_involution {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → α)
    (hf_mem : ∀ x ∈ s, f x ∈ s) (hf_inv : ∀ x ∈ s, f (f x) = x) (hf_ne : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, by simpa using hn.symm⟩
    · set s' := (s.erase x).erase (f x)
      have hfx : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hf_ne x hx, hf_mem x hx⟩
      have hcard : s'.card + 2 = n := by
        have h1 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hfx
        have h2 := Finset.card_erase_add_one hx
        omega
      have h_even : Even s'.card := by
        apply ih s'.card (by omega) s'
        · intro y hy
          simp only [s', Finset.mem_erase] at hy ⊢
          refine ⟨fun h => hy.2.1 (by rw [← hf_inv y hy.2.2, h, hf_inv x hx]),
                  fun h => hy.1 (by rw [← hf_inv y hy.2.2, h]),
                  hf_mem y hy.2.2⟩
        · intro y hy
          simp only [s', Finset.mem_erase] at hy
          exact hf_inv y hy.2.2
        · intro y hy
          simp only [s', Finset.mem_erase] at hy
          exact hf_ne y hy.2.2
        · rfl
      rcases h_even with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

private lemma odd_card_of_unique_fp_involution {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → α) (x₀ : α)
    (hx₀ : x₀ ∈ s)
    (hf_mem : ∀ x ∈ s, f x ∈ s) (hf_inv : ∀ x ∈ s, f (f x) = x)
    (hf_fp : ∀ x ∈ s, f x = x ↔ x = x₀) :
    Odd s.card := by
  have heven : Even (s.erase x₀).card := by
    apply even_card_of_fp_free_involution (s.erase x₀) f
    · intro x hx
      rw [Finset.mem_erase] at hx ⊢
      refine ⟨fun h => hx.1 ?_, hf_mem x hx.2⟩
      have hx0_fp : f x₀ = x₀ := (hf_fp x₀ hx₀).mpr rfl
      rw [← hf_inv x hx.2, h, hx0_fp]
    · intro x hx; exact hf_inv x (Finset.mem_of_mem_erase hx)
    · intro x hx
      rw [Finset.mem_erase] at hx
      exact mt (hf_fp x hx.2).mp hx.1
  rcases heven with ⟨k, hk⟩
  have h1 := Finset.card_erase_add_one hx₀
  exact ⟨k, by omega⟩

private lemma rev_ne_self {m : ℕ} (x : Fin (2 * m)) : x.rev ≠ x := by
  intro h
  have hval := congrArg Fin.val h
  rw [Fin.val_rev] at hval
  omega

private def revPair (m : ℕ) : Sym2 (Fin (2 * m)) → Sym2 (Fin (2 * m)) :=
  Sym2.map Fin.rev

private lemma revPair_revPair {m : ℕ} (p : Sym2 (Fin (2 * m))) :
    revPair m (revPair m p) = p := by
  induction p using Sym2.ind with
  | _ a b => simp [revPair]

private lemma pairDiff_revPair {m : ℕ} (p : Sym2 (Fin (2 * m))) :
    pairDiff (2 * m) (revPair m p) = pairDiff (2 * m) p := by
  induction p using Sym2.ind with
  | _ a b =>
    change ((a.rev : ℤ) - (b.rev : ℤ)).natAbs = ((a : ℤ) - (b : ℤ)).natAbs
    have ha : (a.rev : ℕ) = 2 * m - (a.val + 1) := Fin.val_rev a
    have hb : (b.rev : ℕ) = 2 * m - (b.val + 1) := Fin.val_rev b
    omega

private lemma isDiag_revPair {m : ℕ} (p : Sym2 (Fin (2 * m))) :
    (revPair m p).IsDiag ↔ p.IsDiag := by
  induction p using Sym2.ind with
  | _ a b => simp [revPair, Sym2.mk_isDiag_iff]

private lemma mem_revPair {m : ℕ} (x : Fin (2 * m)) (p : Sym2 (Fin (2 * m))) :
    x ∈ revPair m p ↔ x.rev ∈ p := by
  induction p using Sym2.ind with
  | _ a b =>
    simp only [revPair, Sym2.map_mk, Sym2.mem_iff]
    constructor <;> rintro (rfl | rfl) <;> simp

private def revPairing (m : ℕ) (M : Finset (Sym2 (Fin (2 * m)))) :
    Finset (Sym2 (Fin (2 * m))) :=
  M.image (revPair m)

private lemma mem_revPairing {m : ℕ} {M : Finset (Sym2 (Fin (2 * m)))}
    {p : Sym2 (Fin (2 * m))} :
    p ∈ revPairing m M ↔ revPair m p ∈ M := by
  simp only [revPairing, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [revPair_revPair]
  · intro hp
    exact ⟨revPair m p, hp, revPair_revPair p⟩

private lemma revPairing_revPairing {m : ℕ} (M : Finset (Sym2 (Fin (2 * m)))) :
    revPairing m (revPairing m M) = M := by
  ext p
  simp [mem_revPairing, revPair_revPair]

private lemma isDistinctDiffPairing_revPairing {m : ℕ} {M : Finset (Sym2 (Fin (2 * m)))}
    (hM : IsDistinctDiffPairing (2 * m) M) :
    IsDistinctDiffPairing (2 * m) (revPairing m M) := by
  rcases hM with ⟨hdiag, hcov, hdiff⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [mem_revPairing] at hp
    rw [← isDiag_revPair]
    exact hdiag _ hp
  · intro x
    rcases hcov x.rev with ⟨p, ⟨hpM, hxp⟩, huniq⟩
    refine ⟨revPair m p, ⟨by rw [mem_revPairing, revPair_revPair]; exact hpM,
      by rwa [mem_revPair]⟩, ?_⟩
    rintro q ⟨hqM, hxq⟩
    rw [mem_revPairing] at hqM
    have hxq' : x.rev ∈ revPair m q := (mem_revPair x.rev q).mpr (by rwa [Fin.rev_rev])
    have hq := huniq (revPair m q) ⟨hqM, hxq'⟩
    rw [← hq, revPair_revPair]
  · intro p hp q hq hpq
    rw [mem_revPairing] at hp hq
    rw [← pairDiff_revPair p, ← pairDiff_revPair q]
    apply hdiff _ hp _ hq
    intro h
    exact hpq (by rw [← revPair_revPair p, h, revPair_revPair])

private def M0 (m : ℕ) : Finset (Sym2 (Fin (2 * m))) :=
  Finset.univ.image (fun x : Fin (2 * m) => s(x, x.rev))

private lemma eq_rev_pair_of_mem {m : ℕ} {x y : Fin (2 * m)} (h : x ∈ s(y, y.rev)) :
    s(y, y.rev) = s(x, x.rev) := by
  rw [Sym2.mem_iff] at h
  rcases h with rfl | rfl
  · rfl
  · rw [Fin.rev_rev, Sym2.eq_swap]

private lemma isDistinctDiffPairing_M0 (m : ℕ) :
    IsDistinctDiffPairing (2 * m) (M0 m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [M0, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨x, rfl⟩
    rw [Sym2.mk_isDiag_iff]
    exact (rev_ne_self x).symm
  · intro x
    refine ⟨s(x, x.rev), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x),
      Sym2.mem_mk_left _ _⟩, ?_⟩
    rintro q ⟨hq, hxq⟩
    simp only [M0, Finset.mem_image, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨y, rfl⟩
    exact eq_rev_pair_of_mem hxq
  · intro p hp q hq hpq hdiff
    simp only [M0, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
    rcases hp with ⟨x, rfl⟩
    rcases hq with ⟨y, rfl⟩
    change ((x : ℤ) - (x.rev : ℤ)).natAbs = ((y : ℤ) - (y.rev : ℤ)).natAbs at hdiff
    have hx : (x.rev : ℕ) = 2 * m - (x.val + 1) := Fin.val_rev x
    have hy : (y.rev : ℕ) = 2 * m - (y.val + 1) := Fin.val_rev y
    have hcases : x.val = y.val ∨ x.val = y.rev.val := by omega
    apply hpq
    rcases hcases with h | h
    · have : x = y := Fin.ext h
      subst this; rfl
    · have : x = y.rev := Fin.ext h
      subst this
      rw [Fin.rev_rev, Sym2.eq_swap]

private lemma revPairing_M0 (m : ℕ) : revPairing m (M0 m) = M0 m := by
  ext p
  rw [mem_revPairing]
  simp only [M0, Finset.mem_image, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨x, hx⟩
  · refine ⟨x, ?_⟩
    rw [← revPair_revPair p, ← hx]
    simp [revPair, Sym2.eq_swap]
  · refine ⟨x, ?_⟩
    rw [← hx]
    simp [revPair, Sym2.eq_swap]

private lemma eq_M0_of_fixed {m : ℕ} {M : Finset (Sym2 (Fin (2 * m)))}
    (hM : IsDistinctDiffPairing (2 * m) M) (hfix : revPairing m M = M) :
    M = M0 m := by
  have hsub : ∀ p ∈ M, p ∈ M0 m := by
    intro p hp
    have hrev_mem : revPair m p ∈ M := by
      rw [← mem_revPairing, hfix]; exact hp
    have hrev_eq : revPair m p = p := by
      by_contra hne
      exact hM.2.2 _ hrev_mem _ hp hne (pairDiff_revPair p)
    induction p using Sym2.ind with
    | _ a b =>
      simp only [revPair, Sym2.map_mk, Sym2.eq_iff] at hrev_eq
      rcases hrev_eq with ⟨ha, _⟩ | ⟨hb, _⟩
      · exact absurd ha (rev_ne_self a)
      · rw [← hb]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
  ext p
  constructor
  · exact hsub p
  · intro hp
    simp only [M0, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨x, rfl⟩
    rcases hM.2.1 x with ⟨q, ⟨hqM, hxq⟩, _⟩
    have hq0 := hsub q hqM
    simp only [M0, Finset.mem_image, Finset.mem_univ, true_and] at hq0
    rcases hq0 with ⟨y, rfl⟩
    rwa [← eq_rev_pair_of_mem hxq]

end OMA.S_mo_390413.Proof

open OMA.S_mo_390413 OMA.S_mo_390413.Proof

theorem OMA.solution : type_of% @OMA.S_mo_390413.main := by
  intro m
  unfold OMA.S_mo_390413.T
  apply odd_card_of_unique_fp_involution _ (revPairing m) (M0 m)
  · simp [isDistinctDiffPairing_M0]
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
    exact isDistinctDiffPairing_revPairing hM
  · intro M _
    exact revPairing_revPairing M
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
    exact ⟨eq_M0_of_fixed hM, fun h => h ▸ revPairing_M0 m⟩
