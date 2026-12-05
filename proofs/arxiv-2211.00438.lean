import OMAStatements.S_arxiv_2211_00438
import Mathlib

/-!
Fix a transversal r₀ and let coord x be the unique Frobenius coordinates of x for r₀.
Then ψ x := coord x 1 is additive, a left inverse of φ, kills g • φ x for π g ≠ 1, and the
other properties follow by expanding x in coordinates; uniqueness by the same expansion.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_00438.main := by
  classical
  intro G Q D _ _ _ _ _ π φG φ hker heq hne hdec
  obtain ⟨r₀⟩ := hne
  have hr : ∀ q, π (r₀.val q) = q := r₀.property.1
  have hr1 : r₀.val 1 = 1 := r₀.property.2
  obtain ⟨coord, hc, hu⟩ : ∃ coord : D → Q → D, (∀ x, ∑ q, r₀.val q • φ (coord x q) = x) ∧
      (∀ x (c : Q → D), ∑ q, r₀.val q • φ (c q) = x → c = coord x) :=
    ⟨fun x => Classical.choose (hdec r₀ x).exists,
      fun x => Classical.choose_spec (hdec r₀ x).exists,
      fun x _ h => (hdec r₀ x).unique h (Classical.choose_spec (hdec r₀ x).exists)⟩
  have hsingle : ∀ (q₀ : Q) (d : D),
      ∑ q, r₀.val q • φ ((Pi.single q₀ d : Q → D) q) = r₀.val q₀ • φ d := by
    intro q₀ d
    rw [Finset.sum_eq_single q₀]
    · rw [Pi.single_eq_same]
    · intro q _ hq
      rw [Pi.single_eq_of_ne hq, map_zero, smul_zero]
    · intro h; exact absurd (Finset.mem_univ q₀) h
  have hadd : ∀ x y, coord (x + y) = coord x + coord y := by
    intro x y
    refine (hu (x + y) (coord x + coord y) ?_).symm
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib, hc]
  let ψ : D →+ D := AddMonoidHom.mk' (fun x => coord x 1) (fun x y => congrFun (hadd x y) 1)
  have hψ : ∀ x, ψ x = coord x 1 := fun x => rfl
  have ha : ∀ x, ψ (φ x) = x := by
    intro x
    have h := hu (φ x) (Pi.single 1 x) (by rw [hsingle, hr1, one_smul])
    rw [hψ, ← h, Pi.single_eq_same]
  have hb : ∀ g x, π g ≠ 1 → ψ (g • φ x) = 0 := by
    intro g x hg
    have hg' : π ((r₀.val (π g))⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, hr, inv_mul_cancel]
    obtain ⟨h, hh⟩ := hker _ hg'
    have e : g • φ x = r₀.val (π g) • φ (h • x) := by
      rw [heq, hh, smul_smul, mul_inv_cancel_left]
    have h2 := hu (g • φ x) (Pi.single (π g) (h • x)) (by rw [hsingle, e])
    rw [hψ, ← h2, Pi.single_eq_of_ne (Ne.symm hg)]
  have hc' : ∀ (r : OMA.S_arxiv_2211_00438.Transversal π) (x : D),
      ∑ q, r.val q • φ (ψ ((r.val q)⁻¹ • x)) = x := by
    intro r x
    obtain ⟨c, hcx⟩ := (hdec r x).exists
    have hψc : ∀ q', ψ ((r.val q')⁻¹ • x) = c q' := by
      intro q'
      have e : (r.val q')⁻¹ • x = ∑ q, ((r.val q')⁻¹ * r.val q) • φ (c q) := by
        rw [← hcx, Finset.smul_sum]
        exact Finset.sum_congr rfl fun q _ => smul_smul _ _ _
      rw [e, map_sum, Finset.sum_eq_single q']
      · rw [inv_mul_cancel, one_smul, ha]
      · intro q _ hq
        apply hb
        rw [map_mul, map_inv, r.property.1, r.property.1]
        intro h1
        exact hq (inv_mul_eq_one.mp h1).symm
      · intro h; exact absurd (Finset.mem_univ q') h
    calc ∑ q, r.val q • φ (ψ ((r.val q)⁻¹ • x)) = ∑ q, r.val q • φ (c q) :=
          Finset.sum_congr rfl fun q _ => by rw [hψc]
      _ = x := hcx
  have hd : ∀ (aG : G ≃* G) (a : D ≃+ D), (∀ g, π (aG g) = 1 ↔ π g = 1) →
      (∀ g x, a (g • x) = aG g • a x) → (∀ x, a (φ x) = φ (a x)) →
      ∀ x, ψ (a x) = a (ψ x) := by
    intro aG a h1 h2 h3 x
    have hax : a x = ∑ q, aG (r₀.val q) • φ (a (coord x q)) := by
      conv_lhs => rw [← hc x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun q _ => by rw [h2, h3]
    rw [hax, map_sum, hψ x, Finset.sum_eq_single 1]
    · rw [hr1, map_one, one_smul, ha]
    · intro q _ hq
      apply hb
      intro h
      exact hq ((hr q).symm.trans ((h1 _).mp h))
    · intro h; exact absurd (Finset.mem_univ 1) h
  refine ⟨ψ, ⟨ha, hb, hc', hd⟩, ?_⟩
  rintro ψ' ⟨ha', hb', -, -⟩
  refine AddMonoidHom.ext fun x => ?_
  rw [hψ]
  conv_lhs => rw [← hc x]
  rw [map_sum, Finset.sum_eq_single 1]
  · rw [hr1, one_smul]
    exact ha' _
  · intro q _ hq
    apply hb'
    rw [hr]
    exact hq
  · intro h; exact absurd (Finset.mem_univ 1) h
