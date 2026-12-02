import OMAStatements.S_mo_444294
import Mathlib

/-!
Proof of mo-444294. Reflexivity: `h = 1 * h`. Transitivity: if `h = n h'` and `h' = n' h''`
with `n' ∈ N_y ≤ N_x`, then `h = (n n') h''`. Antisymmetry: both inclusions give `N_x = N_y`;
then every `h ∈ H_x` is `n h'` with `n ∈ N_x = N_y ≤ H_y` and `h' ∈ H_y`, so `H_x ≤ H_y`, and
symmetrically, so the pairs coincide.
-/

open OMA.S_mo_444294

theorem OMA.solution : type_of% @OMA.S_mo_444294.main := by
  intro G _
  have hrefl : ∀ x : NPair G, rel x x := fun x =>
    ⟨le_rfl, fun h hh => ⟨1, x.N.one_mem, h, hh, (one_mul h).symm⟩⟩
  have htrans : ∀ x y z : NPair G, rel x y → rel y z → rel x z := by
    rintro x y z ⟨hN1, hH1⟩ ⟨hN2, hH2⟩
    refine ⟨hN2.trans hN1, fun h hh => ?_⟩
    obtain ⟨n, hn, h', hh', rfl⟩ := hH1 h hh
    obtain ⟨n', hn', h'', hh'', rfl⟩ := hH2 h' hh'
    exact ⟨n * n', x.N.mul_mem hn (hN1 hn'), h'', hh'', (mul_assoc _ _ _).symm⟩
  have hsub : ∀ x y : NPair G, rel x y → rel y x → x.H ≤ y.H := by
    rintro x y ⟨hN1, hH1⟩ ⟨hN2, -⟩ h hh
    obtain ⟨n, hn, h', hh', rfl⟩ := hH1 h hh
    exact y.H.mul_mem (y.le (hN2 hn)) hh'
  have hanti : ∀ x y : NPair G, rel x y → rel y x → x = y := by
    intro x y hxy hyx
    have hH := le_antisymm (hsub x y hxy hyx) (hsub y x hyx hxy)
    have hN := le_antisymm hyx.1 hxy.1
    cases x; cases y
    simp only at hH hN
    subst hH hN
    rfl
  exact { refl := hrefl, trans := htrans, antisymm := hanti }
