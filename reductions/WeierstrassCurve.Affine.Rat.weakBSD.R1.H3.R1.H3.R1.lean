import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3
-- Credit: @goncalomsdias
--
-- Splits the Mordell-Weil side from the Selmer / analytic side.
--
-- H1 is the Mordell-Weil theorem over ℚ: `E(ℚ)` is finitely generated (known, not in Mathlib).
-- H2 is what is left once the growth of `#(E(ℚ)/2ⁿE(ℚ))` is known: if that count is eventually
-- nonzero and multiplies by `2 ^ r` at each step, then the analytic order `a` exists, the
-- counts `#Ш(E)[2ⁿ]` are eventually nonzero and multiply by `2 ^ c` at each step, and
-- `a = r + c`.
--
-- Proved here (`FGGrowth.good_of_fg`): for every finitely generated abelian group `G` there are
-- `r` and `M` with `#(G/2ⁿG) ≠ 0` and `#(G/2ⁿ⁺¹G) = 2 ^ r * #(G/2ⁿG)` for all `n ≥ M`. The proof
-- uses the structure theorem `G ≃ ℤ^k × T` with `T` finite: on `ℤ^k` the index is `(2 ^ n) ^ k`,
-- and on a finite group the descending chain `2ⁿT` is eventually constant.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1

open scoped DirectSum

namespace FGGrowth

variable {G : Type*} [AddCommGroup G] {H : Type*} [AddCommGroup H]

theorem idx_equiv (e : G ≃+ H) (n : ℕ) : (nsmulAddMonoidHom (2 ^ n) : (G) →+ (G)).range.index = (nsmulAddMonoidHom (2 ^ n) : (H) →+ (H)).range.index := by
  rw [← AddSubgroup.index_map_equiv _ e]
  congr 1
  ext y
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
  constructor
  · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
    exact ⟨e z, by simp⟩
  · rintro ⟨z, rfl⟩
    exact ⟨2 ^ n • e.symm z, ⟨e.symm z, rfl⟩, by simp⟩

theorem idx_prod (n : ℕ) : (nsmulAddMonoidHom (2 ^ n) : (G × H) →+ (G × H)).range.index = (nsmulAddMonoidHom (2 ^ n) : (G) →+ (G)).range.index * (nsmulAddMonoidHom (2 ^ n) : (H) →+ (H)).range.index := by
  rw [← AddSubgroup.index_prod]
  congr 1
  ext ⟨a, b⟩
  simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, AddSubgroup.mem_prod, Prod.exists,
    Prod.smul_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨x, y, rfl, rfl⟩; exact ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
  · rintro ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩; exact ⟨x, y, rfl, rfl⟩

theorem good_prod (hG : (∃ r M, ∀ n, M ≤ n → (nsmulAddMonoidHom (2 ^ n) : (G) →+ (G)).range.index ≠ 0 ∧
      (nsmulAddMonoidHom (2 ^ (n + 1)) : (G) →+ (G)).range.index = 2 ^ r * (nsmulAddMonoidHom (2 ^ n) : (G) →+ (G)).range.index)) (hH : (∃ r M, ∀ n, M ≤ n → (nsmulAddMonoidHom (2 ^ n) : (H) →+ (H)).range.index ≠ 0 ∧
      (nsmulAddMonoidHom (2 ^ (n + 1)) : (H) →+ (H)).range.index = 2 ^ r * (nsmulAddMonoidHom (2 ^ n) : (H) →+ (H)).range.index)) : (∃ r M, ∀ n, M ≤ n → (nsmulAddMonoidHom (2 ^ n) : (G × H) →+ (G × H)).range.index ≠ 0 ∧
      (nsmulAddMonoidHom (2 ^ (n + 1)) : (G × H) →+ (G × H)).range.index = 2 ^ r * (nsmulAddMonoidHom (2 ^ n) : (G × H) →+ (G × H)).range.index) := by
  obtain ⟨r, M, h⟩ := hG
  obtain ⟨r', M', h'⟩ := hH
  refine ⟨r + r', max M M', fun n hn => ?_⟩
  obtain ⟨a, b⟩ := h n (le_trans (le_max_left _ _) hn)
  obtain ⟨a', b'⟩ := h' n (le_trans (le_max_right _ _) hn)
  rw [idx_prod, idx_prod, b, b']
  exact ⟨mul_ne_zero a a', by ring⟩

theorem good_of_equiv (e : G ≃+ H) (hG : (∃ r M, ∀ n, M ≤ n → (nsmulAddMonoidHom (2 ^ n) : (G) →+ (G)).range.index ≠ 0 ∧
      (nsmulAddMonoidHom (2 ^ (n + 1)) : (G) →+ (G)).range.index = 2 ^ r * (nsmulAddMonoidHom (2 ^ n) : (G) →+ (G)).range.index)) : (∃ r M, ∀ n, M ≤ n → (nsmulAddMonoidHom (2 ^ n) : (H) →+ (H)).range.index ≠ 0 ∧
      (nsmulAddMonoidHom (2 ^ (n + 1)) : (H) →+ (H)).range.index = 2 ^ r * (nsmulAddMonoidHom (2 ^ n) : (H) →+ (H)).range.index) := by
  obtain ⟨r, M, h⟩ := hG
  refine ⟨r, M, fun n hn => ?_⟩
  rw [← idx_equiv e, ← idx_equiv e]
  exact h n hn

theorem idx_int (n : ℕ) : (nsmulAddMonoidHom (2 ^ n) : (ℤ) →+ (ℤ)).range.index = 2 ^ n := by
  have : (nsmulAddMonoidHom (2 ^ n) : ℤ →+ ℤ).range = AddSubgroup.zmultiples ((2 : ℤ) ^ n) := by
    ext y
    simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, by simp [mul_comm]⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, by simp [mul_comm]⟩
  rw [this, Int.index_zmultiples]
  simp [Int.natAbs_pow]

theorem idx_pi_int (k n : ℕ) : (nsmulAddMonoidHom (2 ^ n) : (Fin k → ℤ) →+ (Fin k → ℤ)).range.index = (2 ^ n) ^ k := by
  have h : (nsmulAddMonoidHom (2 ^ n) : (Fin k → ℤ) →+ (Fin k → ℤ)).range =
      AddSubgroup.pi Set.univ (fun _ : Fin k => (nsmulAddMonoidHom (2 ^ n) : ℤ →+ ℤ).range) := by
    ext y
    simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, AddSubgroup.mem_pi, Set.mem_univ,
      forall_true_left]
    constructor
    · rintro ⟨x, rfl⟩ i; exact ⟨x i, rfl⟩
    · intro hy
      choose x hx using hy
      exact ⟨x, funext hx⟩
  have h2 := idx_int n
  rw [h, AddSubgroup.index_pi]
  simp [h2]

theorem good_pi_int (k : ℕ) : (∃ r M, ∀ n, M ≤ n → (nsmulAddMonoidHom (2 ^ n) : (Fin k → ℤ) →+ (Fin k → ℤ)).range.index ≠ 0 ∧
      (nsmulAddMonoidHom (2 ^ (n + 1)) : (Fin k → ℤ) →+ (Fin k → ℤ)).range.index = 2 ^ r * (nsmulAddMonoidHom (2 ^ n) : (Fin k → ℤ) →+ (Fin k → ℤ)).range.index) :=
  ⟨k, 0, fun n _ => by
    rw [idx_pi_int, idx_pi_int]
    exact ⟨by positivity, by rw [pow_succ, mul_pow]; ring⟩⟩

theorem range_anti {m n : ℕ} (h : n ≤ m) :
    (nsmulAddMonoidHom (2 ^ m) : G →+ G).range ≤ (nsmulAddMonoidHom (2 ^ n) : G →+ G).range := by
  rintro _ ⟨y, rfl⟩
  refine ⟨2 ^ (m - n) • y, ?_⟩
  simp only [nsmulAddMonoidHom_apply, smul_smul]
  rw [← pow_add, Nat.add_sub_cancel' h]

theorem good_of_finite [Finite G] : (∃ r M, ∀ n, M ≤ n → (nsmulAddMonoidHom (2 ^ n) : (G) →+ (G)).range.index ≠ 0 ∧
      (nsmulAddMonoidHom (2 ^ (n + 1)) : (G) →+ (G)).range.index = 2 ^ r * (nsmulAddMonoidHom (2 ^ n) : (G) →+ (G)).range.index) := by
  let a : ℕ →o (AddSubgroup G)ᵒᵈ :=
    ⟨fun n => OrderDual.toDual (nsmulAddMonoidHom (2 ^ n) : G →+ G).range,
      fun n m h => range_anti h⟩
  obtain ⟨M, hM⟩ := WellFoundedGT.monotone_chain_condition a
  refine ⟨0, M, fun n hn => ⟨AddSubgroup.index_ne_zero_of_finite, ?_⟩⟩
  have h1 : (nsmulAddMonoidHom (2 ^ (n + 1)) : G →+ G).range =
      (nsmulAddMonoidHom (2 ^ n) : G →+ G).range :=
    OrderDual.toDual.injective ((hM (n + 1) (by omega)).symm.trans (hM n hn))
  rw [h1]; simp

theorem good_of_fg [hG : AddGroup.FG G] : (∃ r M, ∀ n, M ≤ n → (nsmulAddMonoidHom (2 ^ n) : (G) →+ (G)).range.index ≠ 0 ∧
      (nsmulAddMonoidHom (2 ^ (n + 1)) : (G) →+ (G)).range.index = 2 ^ r * (nsmulAddMonoidHom (2 ^ n) : (G) →+ (G)).range.index) := by
  obtain ⟨k, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  have hF : (∃ r M, ∀ n, M ≤ n → (nsmulAddMonoidHom (2 ^ n) : (Fin k →₀ ℤ) →+ (Fin k →₀ ℤ)).range.index ≠ 0 ∧
      (nsmulAddMonoidHom (2 ^ (n + 1)) : (Fin k →₀ ℤ) →+ (Fin k →₀ ℤ)).range.index = 2 ^ r * (nsmulAddMonoidHom (2 ^ n) : (Fin k →₀ ℤ) →+ (Fin k →₀ ℤ)).range.index) :=
    good_of_equiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin k)).symm.toAddEquiv (good_pi_int k)
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Finite (⨁ i : ι, ZMod (p i ^ e i)) :=
    Finite.of_equiv _ (DirectSum.addEquivProd (fun i => ZMod (p i ^ e i))).symm.toEquiv
  exact good_of_equiv f.symm (good_prod hF good_of_finite)

end FGGrowth

/-- Mordell-Weil over `ℚ`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], AddGroup.FG E.Point

/-- The Selmer / analytic core, relative to a known growth exponent `r` of `#(E(ℚ)/2ⁿE(ℚ))`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∀ r M₀ : ℕ, (∀ n, M₀ ≤ n → D n ≠ 0 ∧ D (n + 1) = 2 ^ r * D n) →
    ∃ a : ℕ,
      (∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) ∧
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 ∧
      ∃ c : ℕ, a = r + c ∧ ∃ M, ∀ n, M ≤ n → s n ≠ 0 ∧ s (n + 1) = 2 ^ c * s n

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.H3 := by
  intro h1 h2 E hE N hN f hf D s
  have hfg : AddGroup.FG E.Point := h1 E
  obtain ⟨r, M₀, hD⟩ := FGGrowth.good_of_fg (G := E.Point)
  obtain ⟨a, hlow, hne, c, rfl, M, hs⟩ := h2 E N f hf r M₀ hD
  refine ⟨r + c, hlow, hne, max M₀ M, fun n hn => ?_⟩
  obtain ⟨d0, d1⟩ := hD n (le_trans (le_max_left _ _) hn)
  obtain ⟨s0, s1⟩ := hs n (le_trans (le_max_right _ _) hn)
  refine ⟨mul_ne_zero d0 s0, ?_⟩
  have d1' : D (n + 1) = 2 ^ r * D n := d1
  have s1' : s (n + 1) = 2 ^ c * s n := s1
  rw [d1', s1']
  ring

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1
