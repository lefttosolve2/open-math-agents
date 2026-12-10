import OMAStatements.S_mo_207078
import Mathlib

open OMA.S_mo_207078

lemma h207_step {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : V →ₛₗ[starRingEnd ℂ] V) (Q : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (T : V ≃ₗ[ℂ] V) (κ : ℂ)
    (P : Submodule ℂ V) (hpos : ∀ x ∈ P, x ≠ 0 → 0 < (κ * Q x (c x)).re)
    (hc : ∀ x, c (T x) = T (c x)) (hQ : ∀ x y, Q (T x) (T y) = Q x y)
    (y : V) (z : V) (hz : z ∈ P) (hTy : T y = y + z) (hTz : T z = z) : z = 0 := by
  by_contra hne
  have hT2 : T (T y) = y + (2 : ℂ) • z := by
    rw [hTy, map_add, hTy, hTz, two_smul]; abel
  have hcz : ∀ (r : ℂ), (starRingEnd ℂ) r = r → c (r • z) = r • c z := by
    intro r hr
    rw [map_smulₛₗ, hr]
  have e1 : Q (T y) (c (T y)) = Q y (c y) := by rw [hc, hQ]
  have e2 : Q (T (T y)) (c (T (T y))) = Q y (c y) := by rw [hc, hc, hQ, hQ]
  rw [hTy] at e1
  rw [hT2] at e2
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  rw [map_add c, hcz 2 h2] at e2
  rw [map_add c] at e1
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at e1 e2
  have hd : Q z (c z) = 0 := by linear_combination (1 / 2 : ℂ) * e2 - e1
  have := hpos z hz hne
  rw [hd, mul_zero, Complex.zero_re] at this
  exact lt_irrefl _ this

theorem OMA.solution : type_of% @OMA.S_mo_207078.main := by
  intro V _ _ _ w F c Q T hinv hanti hspan hpos hF hc hQ hnil
  set N : V →ₗ[ℂ] V := T.toLinearMap - 1 with hN
  have hNapp : ∀ v, N v = T v - v := fun v => by simp [hN]
  -- T preserves each Hodge piece
  have hTP : ∀ p, ∀ x ∈ HodgePiece w F c p, T x ∈ HodgePiece w F c p := by
    intro p x hx
    refine ⟨hF p x hx.1, ?_⟩
    show c (T x) ∈ F (w - p)
    rw [hc]
    exact hF _ _ hx.2
  have hNP : ∀ p, ∀ x ∈ HodgePiece w F c p, N x ∈ HodgePiece w F c p := by
    intro p x hx
    rw [hNapp]
    exact Submodule.sub_mem _ (hTP p x hx) hx
  -- the key step: N (N y) = 0 forces N y = 0
  have hkey : ∀ p, ∀ y ∈ HodgePiece w F c p, N (N y) = 0 → N y = 0 := by
    intro p y hy hNN
    apply h207_step c Q T (Complex.I ^ (2 * p - w)) (HodgePiece w F c p) (hpos p) hc hQ y (N y)
      (hNP p y hy)
    · rw [hNapp]; abel
    · rw [hNapp] at hNN
      exact (sub_eq_zero.1 hNN)
  have hind : ∀ j : ℕ, ∀ p, ∀ y ∈ HodgePiece w F c p, (N ^ (j + 1)) y = 0 → N y = 0 := by
    intro j
    induction j with
    | zero => intro p y _ h; simpa using h
    | succ j ih =>
      intro p y hy h
      apply hkey p y hy
      apply ih p (N y) (hNP p y hy)
      rw [← Module.End.mul_apply, ← pow_succ]
      exact h
  obtain ⟨k, hk⟩ := hnil
  have hfix : ∀ p, ∀ y ∈ HodgePiece w F c p, T y = y := by
    intro p y hy
    have hNy : N y = 0 := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, pow_zero] at hk
        have : (1 : Module.End ℂ V) y = 0 := by rw [hk]; rfl
        have hy0 : y = 0 := this
        rw [hy0, map_zero]
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        apply hind j p y hy
        rw [hk]
        rfl
    rw [hNapp] at hNy
    exact sub_eq_zero.1 hNy
  apply LinearEquiv.ext
  intro x
  have hx : x ∈ (⨆ p : ℤ, HodgePiece w F c p) := by rw [hspan]; trivial
  show T x = x
  refine Submodule.iSup_induction (fun p : ℤ => HodgePiece w F c p) (motive := fun x => T x = x) hx
    ?_ ?_ ?_
  · intro p y hy
    exact hfix p y hy
  · exact map_zero T
  · intro a b ha hb
    show T (a + b) = a + b
    rw [map_add, ha, hb]
