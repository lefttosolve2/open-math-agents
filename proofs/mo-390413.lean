import OMAStatements.S_mo_390413

namespace OMA.MO390413

open OMA.S_mo_390413

theorem rev_iff {n : ℕ} (x a : Fin n) : x = Fin.rev a ↔ Fin.rev x = a := by
  constructor
  · rintro rfl; simp
  · rintro rfl; simp

theorem rp_rp {n : ℕ} (p : Sym2 (Fin n)) : Sym2.map Fin.rev (Sym2.map Fin.rev p) = p := by
  induction p using Sym2.ind with
  | h a b => simp [Sym2.map_mk]

theorem pairDiff_rp {n : ℕ} (p : Sym2 (Fin n)) :
    pairDiff n (Sym2.map Fin.rev p) = pairDiff n p := by
  induction p using Sym2.ind with
  | h a b =>
    have ha := a.isLt
    have hb := b.isLt
    simp only [Sym2.map_mk, pairDiff, Sym2.lift_mk, Fin.val_rev]
    have e1 : ((n - (a + 1) : ℕ) : ℤ) = (n : ℤ) - (a : ℤ) - 1 := by omega
    have e2 : ((n - (b + 1) : ℕ) : ℤ) = (n : ℤ) - (b : ℤ) - 1 := by omega
    rw [e1, e2]
    omega

theorem mem_rp {n : ℕ} (x : Fin n) (p : Sym2 (Fin n)) :
    x ∈ Sym2.map Fin.rev p ↔ Fin.rev x ∈ p := by
  induction p using Sym2.ind with
  | h a b =>
    simp only [Sym2.map_mk, Sym2.mem_iff, rev_iff]

theorem mem_R {n : ℕ} (M : Finset (Sym2 (Fin n))) (q : Sym2 (Fin n)) :
    q ∈ M.image (Sym2.map Fin.rev) ↔ Sym2.map Fin.rev q ∈ M := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    rw [rp_rp]; exact hp
  · intro h
    exact Finset.mem_image.mpr ⟨_, h, rp_rp q⟩

theorem valid_R {n : ℕ} {M : Finset (Sym2 (Fin n))} (hM : IsDistinctDiffPairing n M) :
    IsDistinctDiffPairing n (M.image (Sym2.map Fin.rev)) := by
  obtain ⟨h1, h2, h3⟩ := hM
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rw [mem_R] at hq
    have := h1 _ hq
    rwa [Sym2.isDiag_map Fin.rev_injective] at this
  · intro x
    obtain ⟨p, ⟨hpM, hxp⟩, hu⟩ := h2 (Fin.rev x)
    refine ⟨Sym2.map Fin.rev p, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_R, rp_rp]; exact hpM
    · rw [mem_rp]; exact hxp
    · rintro q ⟨hq, hxq⟩
      rw [mem_R] at hq
      have := hu (Sym2.map Fin.rev q) ⟨hq, by rw [mem_rp, Fin.rev_rev]; exact hxq⟩
      rw [← this, rp_rp]
  · intro p hp q hq hpq
    rw [mem_R] at hp hq
    have hne : Sym2.map Fin.rev p ≠ Sym2.map Fin.rev q := by
      intro h; apply hpq
      rw [← rp_rp p, h, rp_rp]
    have := h3 _ hp _ hq hne
    rwa [pairDiff_rp, pairDiff_rp] at this

theorem R_R {n : ℕ} (M : Finset (Sym2 (Fin n))) :
    (M.image (Sym2.map Fin.rev)).image (Sym2.map Fin.rev) = M := by
  ext q
  rw [mem_R, mem_R, rp_rp]

theorem rev_ne {m : ℕ} (a : Fin (2 * m)) : Fin.rev a ≠ a := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_rev] at this
  have := a.isLt
  omega

/-- The candidate fixed pairing. -/
def M0 (m : ℕ) : Finset (Sym2 (Fin (2 * m))) :=
  Finset.univ.image (fun x : Fin (2 * m) => s(x, Fin.rev x))

theorem fixed_form {m : ℕ} {M : Finset (Sym2 (Fin (2 * m)))}
    (hM : IsDistinctDiffPairing (2 * m) M) (hfix : M.image (Sym2.map Fin.rev) = M)
    (q : Sym2 (Fin (2 * m))) (hq : q ∈ M) : ∃ a, q = s(a, Fin.rev a) := by
  have hq' : Sym2.map Fin.rev q ∈ M := by
    rw [← mem_R, hfix]; exact hq
  have heq : Sym2.map Fin.rev q = q := by
    by_contra hne
    exact hM.2.2 _ hq' _ hq hne (pairDiff_rp q)
  induction q using Sym2.ind with
  | h a b =>
    rw [Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 (rev_ne a)
    · exact ⟨a, by rw [h1]⟩

theorem M0_fixed_iff (m : ℕ) (q : Sym2 (Fin (2 * m))) :
    q ∈ M0 m → Sym2.map Fin.rev q ∈ M0 m := by
  intro hq
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq
  refine Finset.mem_image.mpr ⟨Fin.rev x, Finset.mem_univ _, ?_⟩
  simp [Sym2.map_mk]

theorem M0_R (m : ℕ) : (M0 m).image (Sym2.map Fin.rev) = M0 m := by
  ext q
  rw [mem_R]
  constructor
  · intro h
    have := M0_fixed_iff m _ h
    rwa [rp_rp] at this
  · exact M0_fixed_iff m q

theorem M0_valid (m : ℕ) : IsDistinctDiffPairing (2 * m) (M0 m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    rw [Sym2.mk_isDiag_iff]
    exact fun h => rev_ne x h.symm
  · intro y
    refine ⟨s(y, Fin.rev y), ⟨Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩,
      Sym2.mem_mk_left _ _⟩, ?_⟩
    rintro q ⟨hq, hyq⟩
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq
    rw [Sym2.mem_iff] at hyq
    rcases hyq with rfl | rfl
    · rfl
    · rw [Fin.rev_rev, Sym2.eq_swap]
  · intro p hp q hq hpq
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq
    intro hd
    apply hpq
    simp only [pairDiff, Sym2.lift_mk, Fin.val_rev] at hd
    have hx := x.isLt
    have hy := y.isLt
    have e1 : ((2 * m - (x + 1) : ℕ) : ℤ) = 2 * (m : ℤ) - (x : ℤ) - 1 := by omega
    have e2 : ((2 * m - (y + 1) : ℕ) : ℤ) = 2 * (m : ℤ) - (y : ℤ) - 1 := by omega
    rw [e1, e2] at hd
    have hcases : (x : ℕ) = y ∨ (x : ℕ) + y + 1 = 2 * m := by omega
    rcases hcases with h | h
    · rw [Fin.ext h]
    · have hy' : Fin.rev x = y := by
        ext; rw [Fin.val_rev]; omega
      rw [← hy', Fin.rev_rev, Sym2.eq_swap]

theorem fixed_eq_M0 {m : ℕ} {M : Finset (Sym2 (Fin (2 * m)))}
    (hM : IsDistinctDiffPairing (2 * m) M) (hfix : M.image (Sym2.map Fin.rev) = M) :
    M = M0 m := by
  ext q
  constructor
  · intro hq
    obtain ⟨a, rfl⟩ := fixed_form hM hfix q hq
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  · intro hq
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨p, ⟨hpM, hxp⟩, _⟩ := hM.2.1 x
    obtain ⟨a, rfl⟩ := fixed_form hM hfix p hpM
    rw [Sym2.mem_iff] at hxp
    rcases hxp with rfl | rfl
    · exact hpM
    · rw [Fin.rev_rev, Sym2.eq_swap]; exact hpM

theorem odd_T (m : ℕ) : Odd (T m) := by
  classical
  let α := {M : Finset (Sym2 (Fin (2 * m))) // IsDistinctDiffPairing (2 * m) M}
  let g : α → α := fun M => ⟨M.1.image (Sym2.map Fin.rev), valid_R M.2⟩
  have hg : Function.Involutive g := fun M => Subtype.ext (R_R M.1)
  let σ : Equiv.Perm α := hg.toPerm g
  have hσ : σ ^ 2 ^ 1 = 1 := by
    refine Equiv.ext (fun M => ?_)
    rw [pow_one, sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    exact hg M
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have key := Equiv.Perm.card_compl_support_modEq hσ
  let x0 : α := ⟨M0 m, M0_valid m⟩
  have hsing : (σ.support)ᶜ = {x0} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    constructor
    · rw [Finset.mem_compl, Equiv.Perm.mem_support, not_not]
      exact Subtype.ext (M0_R m)
    · intro x hx
      rw [Finset.mem_compl, Equiv.Perm.mem_support, not_not] at hx
      have hfix : x.1.image (Sym2.map Fin.rev) = x.1 := congrArg Subtype.val hx
      exact Subtype.ext (fixed_eq_M0 x.2 hfix)
  rw [hsing, Finset.card_singleton] at key
  have hT : T m = Fintype.card α := by
    rw [Fintype.card_subtype]
    rfl
  rw [hT, Nat.odd_iff]
  exact key.symm

end OMA.MO390413

theorem OMA.solution : type_of% @OMA.S_mo_390413.main := by
  intro m
  exact OMA.MO390413.odd_T m
