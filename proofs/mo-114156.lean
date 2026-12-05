import OMAStatements.S_mo_114156
import Mathlib

open OMA.S_mo_114156 Set
namespace OMA.CoverEssential

/-- A fiber inside U supports a bump on the base with a prescribed zero at its antipode. -/
private theorem fiber_bump {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
    [CompactSpace X] [T2Space K] [CompactSpace K] (p : C(X,K)) (σ : C(K,K))
    (hirr : ∀ F : Set X, IsClosed F → p '' F = univ → F = univ)
    (hfree : ∀ y, σ y ≠ y) (U : Set X) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (y : K) (b : C(K,ℝ)), b y = 1 ∧ b (σ y) = 0 ∧
      (∀ k, b k ∈ Icc 0 1) ∧ ∀ x, b (p x) ≠ 0 → x ∈ U := by
  let B := p '' Uᶜ
  have closed : IsClosed B := (hU.isClosed_compl.isCompact.image p.continuous).isClosed
  have small : B ≠ univ := fun h => by
    have e := hirr Uᶜ hU.isClosed_compl h
    obtain ⟨x,hx⟩ := hne
    exact (show x ∈ Uᶜ from e.symm ▸ Set.mem_univ x) hx
  obtain ⟨y,hy⟩ := (Set.ne_univ_iff_exists_notMem B).mp small
  have hd : Disjoint (B ∪ {σ y}) {y} := by
    rw [Set.disjoint_singleton_right]
    exact fun h => h.elim hy (fun h => hfree y (Set.mem_singleton_iff.mp h).symm)
  obtain ⟨b,hb0,hb1,hb⟩ := exists_continuous_zero_one_of_isClosed
    (closed.union isClosed_singleton) isClosed_singleton hd
  refine ⟨y,b,hb1 (Set.mem_singleton _),hb0 (Or.inr (Set.mem_singleton _)),hb,?_⟩
  intro x h
  by_contra hx
  exact h (hb0 (Or.inl ⟨x,hx,rfl⟩))

private theorem bump_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v u : E) (t e : ℝ) (ht : t ∈ Icc 0 1) (h : ‖v-u‖ ≤ e) :
    ‖(2*t) • v - u‖ ≤ ‖u‖ + 2*e := by
  have he : 0 ≤ e := (norm_nonneg _).trans h
  have iden : (2*t) • v - u = (2*t) • (v-u) + (2*t-1) • u := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [iden]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [ht.1] : 0 ≤ 2*t)]
  have hs : |2*t-1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  nlinarith [mul_le_mul_of_nonneg_right hs (norm_nonneg u),
    mul_le_mul_of_nonneg_left h (by linarith [ht.1] : 0 ≤ 2*t),
    mul_le_mul_of_nonneg_right ht.2 he]

end OMA.CoverEssential

set_option maxHeartbeats 900000 in
theorem OMA.solution : type_of% @OMA.S_mo_114156.main := by
  intro 𝕜 _ X K _ _ _ _ _ _ p σ ρ cover hσ free _ _ h Z _ _ r hr iso
  apply AddMonoidHomClass.isometry_of_norm r
  intro u
  have contract (w : odd 𝕜 ρ) : ‖r w‖ ≤ ‖w‖ :=
    (r.le_opNorm w).trans (by simpa using mul_le_mul_of_nonneg_right hr (norm_nonneg w))
  apply le_antisymm (contract u)
  by_contra! bad
  let e := (‖u‖-‖r u‖)/8
  have he : 0 < e := by unfold e; linarith
  have he' : 0 ≤ ‖u‖-e := by unfold e; linarith [norm_nonneg u, norm_nonneg (r u)]
  obtain ⟨x₀,hx₀⟩ : ∃ x : X, ‖u‖-e < ‖u.val x‖ := by
    by_contra! hn
    have hh : ‖u.val‖ ≤ ‖u‖-e := (u.val.norm_le he').mpr hn
    change ‖u‖ ≤ ‖u‖-e at hh
    linarith
  let v := u.val x₀
  let U := {x : X | ‖v-u.val x‖ < e}
  have ho : IsOpen U := isOpen_lt (continuous_const.sub u.val.continuous).norm continuous_const
  obtain ⟨y,b,by1,by0,br,bs⟩ := OMA.CoverEssential.fiber_bump p σ cover.2.2 free U ho
    ⟨x₀, by simpa [U,v] using he⟩
  let g : odd 𝕜 σ := ⟨⟨fun k => (2*(b k-b (σ k))) • v, by fun_prop⟩, by
    intro k
    change (2*(b (σ k)-b (σ (σ k)))) • v = -((2*(b k-b (σ k))) • v)
    rw [hσ, ←neg_smul]
    congr 1
    ring⟩
  let w := pullback 𝕜 p σ ρ h g
  have peak : 2*‖v‖ ≤ ‖g‖ := by
    have hy := g.val.norm_coe_le_norm y
    change ‖(2*(b y-b (σ y))) • v‖ ≤ ‖g‖ at hy
    rw [by1,by0, sub_zero, mul_one, norm_smul, Real.norm_of_nonneg (by norm_num)] at hy
    exact hy
  have preserved : ‖r w‖ = ‖g‖ := by
    simpa [w] using iso.dist_eq g 0
  have err : ‖w-u‖ ≤ ‖u‖+2*e := by
    change ‖(w-u : odd 𝕜 ρ).val‖ ≤ ‖u‖+2*e
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    let t := b (p x)-b (σ (p x))
    change ‖(2*t) • v-u.val x‖ ≤ ‖u‖+2*e
    have h1 := br (p x)
    have h2 := br (σ (p x))
    have localU (j : X) (hj : 0 < b (p j)) : ‖v-u.val j‖ ≤ e := le_of_lt (bs j hj.ne')
    have small : ‖(2*t) • v-u.val x‖ ≤ ‖u.val x‖+2*e := by
      rcases lt_trichotomy 0 t with ht | ht | ht
      · apply OMA.CoverEssential.bump_bound
        · exact ⟨ht.le,by dsimp [t]; linarith [h1.2,h2.1]⟩
        · exact localU x (by dsimp [t] at ht; linarith [h2.1])
      · simp [←ht, he.le]
      · have hn : ‖v-(-u.val x)‖ ≤ e := by
          rw [←u.property x]
          apply localU
          rw [h x]
          dsimp [t] at ht
          linarith [h1.1]
        have hb := OMA.CoverEssential.bump_bound v (-u.val x) (-t) e
          ⟨by linarith, by dsimp [t]; linarith [h1.1,h2.2]⟩ hn
        rw [mul_neg, neg_smul, neg_sub_neg, norm_sub_rev, norm_neg] at hb
        exact hb
    exact small.trans (add_le_add_left (u.val.norm_coe_le_norm x) _)
  have distbound : ‖r w-r u‖ ≤ ‖u‖+2*e := (r.map_sub w u) ▸ (contract (w-u)).trans err
  have total : ‖r w‖ ≤ ‖r w-r u‖+‖r u‖ := by simpa using norm_add_le (r w-r u) (r u)
  change ‖u‖-e < ‖v‖ at hx₀
  rw [preserved] at total
  unfold e at hx₀ err distbound
  linarith
