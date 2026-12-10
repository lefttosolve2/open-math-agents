import OMAStatements.S_arxiv_2607_06434
import Mathlib

open OMA.S_arxiv_2607_06434

open Equiv

theorem sign_addRight_eq_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (b : ZMod p) :
    Perm.sign (Equiv.addRight b : Perm (ZMod p)) = 1 := by
  have key : ∀ n : ℕ, ∀ x, ((Equiv.addRight b : Perm (ZMod p)) ^ n) x = x + n • b := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', Perm.mul_apply, ih, Equiv.coe_addRight, succ_nsmul]
      abel
  have hpow : (Equiv.addRight b : Perm (ZMod p)) ^ p = 1 := by
    ext x
    rw [key, Perm.one_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, add_zero]
  have h := congrArg Perm.sign hpow
  rw [map_pow, map_one] at h
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  rcases Int.units_eq_one_or (Perm.sign (Equiv.addRight b : Perm (ZMod p))) with h1 | h1
  · exact h1
  · rw [h1, hodd.neg_one_pow] at h; exact absurd h (by decide)

theorem gen_sign (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (g : (ZMod p)ˣ)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    Perm.sign (MulAction.toPerm g : Perm (ZMod p)) = -1 := by
  have hpr : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hpr.two_le; omega
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hg1 : g ≠ 1 := by
    intro h; rw [h, orderOf_one] at hord; omega
  have hmove : ∀ y : ZMod p, (MulAction.toPerm g : Perm (ZMod p)) y = y ↔ y = 0 := by
    intro y
    simp only [MulAction.toPerm_apply, Units.smul_def]
    constructor
    · intro h
      by_contra hy
      apply hg1
      ext
      have : ((g : ZMod p) - 1) * y = 0 := by
        rw [sub_mul, one_mul, sub_eq_zero]; simpa [Units.smul_def] using h
      have := (mul_eq_zero.1 this).resolve_right hy
      simpa [sub_eq_zero] using this
    · rintro rfl; simp
  have hcyc : (MulAction.toPerm g : Perm (ZMod p)).IsCycle := by
    refine ⟨1, fun h => one_ne_zero ((hmove 1).1 h), fun y hy => ?_⟩
    have hy0 : y ≠ 0 := fun h => hy ((hmove y).2 h)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hg (Units.mk0 y hy0))
    refine ⟨k, ?_⟩
    have hz : (MulAction.toPerm g : Perm (ZMod p)) ^ k = MulAction.toPerm (g ^ k) :=
      (map_zpow (MulAction.toPermHom (ZMod p)ˣ (ZMod p)) g k).symm
    rw [hz, hk]
    simp [Units.smul_def]
  have hsupp : (MulAction.toPerm g : Perm (ZMod p)).support = Finset.univ.erase 0 := by
    ext y
    simp only [Perm.mem_support, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    rw [hmove]
  rw [hcyc.sign, hsupp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have : Even (p - 1) := by
    rcases hpr.eq_two_or_odd' with h | h
    · omega
    · exact Nat.Odd.sub_odd h odd_one
  rw [this.neg_one_pow]


theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06434.main := by
  classical
  intro p _ hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hpr : p.Prime := Fact.out
  have hs := gen_sign p hp g hg
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have heven : Even (p - 1) := by
    rcases hpr.eq_two_or_odd' with h | h
    · omega
    · exact Nat.Odd.sub_odd h odd_one
  constructor
  · intro a b
    have haff : affinePerm a b = Equiv.addRight b * MulAction.toPerm a := by
      exact Equiv.ext fun x => rfl
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg a)
    rw [Equiv.Perm.mem_alternatingGroup, haff, map_mul, sign_addRight_eq_one p hp b, one_mul,
      ← MulAction.toPermHom_apply, map_zpow, map_zpow, MulAction.toPermHom_apply, hs]
    constructor
    · intro h
      rcases Int.even_or_odd k with he | ho
      · obtain ⟨j, rfl⟩ := he
        exact ⟨g ^ j, by rw [zpow_add]⟩
      · rw [ho.neg_one_zpow] at h; exact absurd h (by decide)
    · rintro ⟨r, hr⟩
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg r)
      rw [← zpow_add] at hr
      have h1 : g ^ (k - (m + m)) = 1 := by rw [zpow_sub, hr, mul_inv_cancel]
      have h2 := orderOf_dvd_iff_zpow_eq_one.2 h1
      rw [hord] at h2
      have h3 : (2 : ℤ) ∣ ((p - 1 : ℕ) : ℤ) := by exact_mod_cast even_iff_two_dvd.1 heven
      have h4 : Even k := by
        rw [even_iff_two_dvd]
        have := dvd_trans h3 h2
        have h5 : (2:ℤ) ∣ m + m := ⟨m, by ring⟩
        have := dvd_add this h5
        simpa using this
      exact h4.neg_one_zpow
  · intro hle
    have hdet : (!![(g : ZMod p), 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 := by
      simp [Matrix.det_fin_two]
    let G := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet
    have hmem := hle ⟨G, rfl⟩
    rw [Equiv.Perm.mem_alternatingGroup] at hmem
    have heq : MulAction.toPermHom (GL (Fin 2) (ZMod p)) (OnePoint (ZMod p)) G =
        (MulAction.toPerm g : Perm (ZMod p)).optionCongr := by
      ext x
      cases x using OnePoint.rec with
      | infty =>
        show G • (OnePoint.infty : OnePoint (ZMod p)) = _
        rw [OnePoint.smul_infty_eq_ite]
        simp [G]
        rfl
      | coe k =>
        show G • ((k : ZMod p) : OnePoint (ZMod p)) = _
        rw [OnePoint.smul_some_eq_ite]
        simp [G]
        rfl
    rw [heq] at hmem
    have h2 : Perm.sign ((MulAction.toPerm g : Perm (ZMod p)).optionCongr : Perm (Option (ZMod p))) = -1 := by
      rw [Equiv.optionCongr_sign, hs]
    have h3 : (-1 : ℤˣ) = 1 := by
      rw [← h2]; convert hmem using 2
      all_goals (congr; all_goals exact Subsingleton.elim _ _)
    exact absurd h3 (by decide)
