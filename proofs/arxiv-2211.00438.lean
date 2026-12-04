import OMAStatements.S_arxiv_2211_00438
import Mathlib

open OMA.S_arxiv_2211_00438 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2211_00438.main := by
  intro G Q D _ _ _ _ _ π φG φ hsurj hequi hT huniq
  classical
  obtain ⟨r0⟩ := hT
  let coord : D → Q → D := fun x => (huniq r0 x).choose
  have coord_spec : ∀ x, (∑ q, r0.val q • φ (coord x q)) = x := fun x => (huniq r0 x).choose_spec.1
  have coord_eq : ∀ x c, (∑ q, r0.val q • φ (c q)) = x → coord x = c :=
    fun x c h => ((huniq r0 x).choose_spec.2 c h).symm
  have hr01 : r0.val 1 = 1 := r0.prop.2
  have L : ∀ (p : Q) (z : D), coord (r0.val p • φ z) = fun q => if q = p then z else 0 := by
    intro p z
    apply coord_eq
    rw [Finset.sum_eq_single p]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  let ψ : D →+ D :=
    { toFun := fun x => coord x 1
      map_zero' := by
        have : coord 0 = fun _ => 0 := coord_eq 0 _ (by simp)
        simp only [this]
      map_add' := by
        intro x y
        have : coord (x + y) = fun q => coord x q + coord y q := by
          apply coord_eq
          simp only [map_add, smul_add, Finset.sum_add_distrib, coord_spec]
        simp only [this] }
  have hψ : ∀ x, ψ x = coord x 1 := fun x => rfl
  have linv : Function.LeftInverse ψ φ := by
    intro y
    rw [hψ]
    have := L 1 y
    rw [hr01, one_smul] at this
    rw [this]; simp
  have M : ∀ g z, π g = 1 → φ (ψ (g • φ z)) = g • φ z := by
    intro g z hg
    obtain ⟨h, rfl⟩ := hsurj g hg
    rw [← hequi, linv]
  have N : ∀ g z, π g ≠ 1 → ψ (g • φ z) = 0 := by
    intro g z hg
    obtain ⟨h, hh⟩ := hsurj ((r0.val (π g))⁻¹ * g) (by simp [r0.prop.1])
    have : g • φ z = r0.val (π g) • φ (h • z) := by
      rw [hequi, hh, smul_smul, mul_inv_cancel_left]
    rw [this, hψ, L]
    simp [Ne.symm hg]
  refine ⟨ψ, ⟨linv, N, ?_, ?_⟩, ?_⟩
  · intro r x
    have key : ∀ q, r.val q • φ (ψ ((r.val q)⁻¹ • x)) = r0.val q • φ (coord x q) := by
      intro q
      conv_lhs => rw [← coord_spec x]
      rw [Finset.smul_sum, map_sum, map_sum, Finset.smul_sum, Finset.sum_eq_single q]
      · rw [smul_smul, M _ _ (by simp [r.prop.1, r0.prop.1]), smul_smul, mul_inv_cancel_left]
      · intro p _ hp
        rw [smul_smul, N _ _ (by simp [r.prop.1, r0.prop.1, inv_mul_eq_one, Ne.symm hp]), map_zero, smul_zero]
      · simp
    rw [Finset.sum_congr rfl (fun q _ => key q), coord_spec]
  · intro aG a haG ha haφ x
    conv_lhs => rw [← coord_spec x]
    rw [map_sum, map_sum, Finset.sum_eq_single 1]
    · rw [ha, haφ, hr01, map_one, one_smul, linv, hψ]
    · intro q _ hq
      rw [ha, haφ, N]
      rw [ne_eq, haG, r0.prop.1]; exact hq
    · simp
  · intro ψ' ⟨_, _, h3, _⟩
    ext x
    have := coord_eq x (fun q => ψ' ((r0.val q)⁻¹ • x)) (h3 r0 x)
    rw [hψ, this]
    simp [hr01]
