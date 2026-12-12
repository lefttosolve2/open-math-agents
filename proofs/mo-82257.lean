import OMAStatements.S_mo_82257
import Mathlib

-- Credit: @pankajarm

open MeasureTheory
open scoped InnerProductSpace

noncomputable section
namespace OMA.X82257
open OMA.S_mo_82257

theorem pos_zero : position 0 0 := by
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t ht
  simp [ht]

theorem pos_add {x1 z1 x2 z2 : H} (h1 : position x1 z1) (h2 : position x2 z2) :
    position (x1 + x2) (z1 + z2) := by
  filter_upwards [h1, h2, Lp.coeFn_add x1 x2, Lp.coeFn_add z1 z2] with t a b c d
  rw [c, d]; simp only [Pi.add_apply]; rw [a, b]; ring

theorem pos_sub {x1 z1 x2 z2 : H} (h1 : position x1 z1) (h2 : position x2 z2) :
    position (x1 - x2) (z1 - z2) := by
  filter_upwards [h1, h2, Lp.coeFn_sub x1 x2, Lp.coeFn_sub z1 z2] with t a b c d
  rw [c, d]; simp only [Pi.sub_apply]; rw [a, b]; ring

theorem pos_smul (c : ℂ) {x z : H} (h : position x z) : position (c • x) (c • z) := by
  filter_upwards [h, Lp.coeFn_smul c x, Lp.coeFn_smul c z] with t a b d
  rw [b, d]; simp only [Pi.smul_apply, smul_eq_mul]; rw [a]; ring

theorem pos_unique {x z1 z2 : H} (h1 : position x z1) (h2 : position x z2) : z1 = z2 := by
  apply Lp.ext
  filter_upwards [h1, h2] with t a b
  rw [a, b]

theorem pos_symm {w1 w2 z1 z2 : H} (hw : position w1 w2) (hz : position z1 z2) :
    ⟪w2, z1⟫_ℂ = ⟪w1, z2⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw, hz] with t a b
  simp only [RCLike.inner_apply]
  rw [a, b, map_mul, Complex.conj_ofReal]; ring

theorem part1 (D : Submodule ℂ H) (hD : ∀ f ∈ D, ∀ p, ∃ g, PolyImage p f g) :
    ∀ f ∈ orbit D, ∃ g ∈ orbit D, position f g := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f0, hf0, p, hp⟩ := hx
    obtain ⟨g', hg'⟩ := hD f0 hf0 (Polynomial.X * p)
    refine ⟨g', Submodule.subset_span ⟨f0, hf0, _, hg'⟩, ?_⟩
    filter_upwards [hp, hg'] with t a b
    rw [b, a]; simp; ring
  | zero => exact ⟨0, Submodule.zero_mem _, pos_zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨g1, h1, p1⟩ := hx
    obtain ⟨g2, h2, p2⟩ := hy
    exact ⟨g1 + g2, Submodule.add_mem _ h1 h2, pos_add p1 p2⟩
  | smul c x _ hx =>
    obtain ⟨g1, h1, p1⟩ := hx
    exact ⟨c • g1, Submodule.smul_mem _ c h1, pos_smul c p1⟩

theorem part2 (D : Submodule ℂ H) (hD : ∀ f ∈ D, ∀ p, ∃ g, PolyImage p f g) :
    ((orbit D).topologicalClosure ≠ ⊤ ↔
      ∃ u : H, u ≠ 0 ∧ ∀ f ∈ D, ∀ p : Polynomial ℂ,
        (∫ t : ℝ, (p.eval (t : ℂ) * f t) * star (u t)) = 0) := by
  have key : ∀ (u : H) (f : H) (p : Polynomial ℂ) (g : H), PolyImage p f g →
      (∫ t : ℝ, (p.eval (t : ℂ) * f t) * star (u t)) = ⟪u, g⟫_ℂ := by
    intro u f p g hg
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg] with t a
    simp only [RCLike.inner_apply]
    rw [a]; rfl
  rw [Ne, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  push Not
  constructor
  · rintro ⟨u, hu, hu0⟩
    refine ⟨u, hu0, fun f hf p => ?_⟩
    obtain ⟨g, hg⟩ := hD f hf p
    rw [key u f p g hg]
    rw [Submodule.mem_orthogonal'] at hu
    exact hu g (Submodule.subset_span ⟨f, hf, p, hg⟩)
  · rintro ⟨u, hu0, hu⟩
    refine ⟨u, ?_, hu0⟩
    rw [Submodule.mem_orthogonal']
    intro g hg
    unfold orbit at hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f0, hf0, p, hp⟩ := hx
      rw [← key u f0 p x hp]; exact hu f0 hf0 p
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]


theorem norm_le {x z : H} (h : position x z) : ‖x‖ ≤ ‖z + Complex.I • x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h, Lp.coeFn_add z (Complex.I • x), Lp.coeFn_smul Complex.I x] with t a b c
  rw [b, Pi.add_apply, c, Pi.smul_apply, a, smul_eq_mul, ← add_mul, norm_mul]
  have h1 : (1 : ℝ) ≤ ‖(t : ℂ) + Complex.I‖ := by
    have := Complex.abs_im_le_norm ((t : ℂ) + Complex.I)
    simpa using this
  nlinarith [norm_nonneg (x t)]

theorem adj_closed (E : Submodule ℂ H) : IsClosed (adjGraph E) := by
  have : adjGraph E = (Prod.fst ⁻¹' (E.topologicalClosure : Set H)) ∩
      (Prod.snd ⁻¹' (E.topologicalClosure : Set H)) ∩
      ⋂ w ∈ restriction E, {z : H × H | ⟪w.2, z.1⟫_ℂ = ⟪w.1, z.2⟫_ℂ} := by
    ext z
    simp only [adjGraph, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
      SetLike.mem_coe, and_assoc]
  rw [this]
  refine ((E.isClosed_topologicalClosure.preimage continuous_fst).inter
    (E.isClosed_topologicalClosure.preimage continuous_snd)).inter
    (isClosed_biInter fun w _ => isClosed_eq ?_ ?_)
  · exact continuous_const.inner continuous_fst
  · exact continuous_const.inner continuous_snd

theorem part3 (D : Submodule ℂ H) (hD : ∀ f ∈ D, ∀ p, ∃ g, PolyImage p f g) :
    (restriction (orbit D) ≠ adjGraph (orbit D) ↔ ¬ IsClosed (orbit D : Set H)) := by
  rw [not_iff_not]
  set O := orbit D with hO
  have P1 := part1 D hD
  have memO : ∀ x z, x ∈ O → position x z → z ∈ O := by
    intro x z hx hz
    obtain ⟨g, hg, hpg⟩ := P1 x hx
    rw [pos_unique hz hpg]; exact hg
  have sub1 : restriction O ⊆ adjGraph O := by
    rintro ⟨z1, z2⟩ ⟨h1, h2⟩
    exact ⟨O.le_topologicalClosure h1, O.le_topologicalClosure (memO _ _ h1 h2),
      fun w hw => pos_symm hw.2 h2⟩
  constructor
  · intro heq
    have hGc : IsClosed (restriction O) := heq ▸ adj_closed O
    let R : Submodule ℂ H :=
      { carrier := {y | ∃ x z, x ∈ O ∧ position x z ∧ y = z + Complex.I • x}
        add_mem' := by
          rintro _ _ ⟨x1, z1, h1, p1, rfl⟩ ⟨x2, z2, h2, p2, rfl⟩
          refine ⟨x1 + x2, z1 + z2, O.add_mem h1 h2, pos_add p1 p2, ?_⟩
          rw [smul_add]; abel
        zero_mem' := ⟨0, 0, O.zero_mem, pos_zero, by simp⟩
        smul_mem' := by
          rintro c _ ⟨x, z, h, p, rfl⟩
          refine ⟨c • x, c • z, O.smul_mem c h, pos_smul c p, ?_⟩
          rw [smul_add, smul_comm c Complex.I x] }
    have hRc : IsClosed (R : Set H) := by
      haveI : IsClosed (restriction O) := hGc
      haveI : CompleteSpace (restriction O) := IsClosed.completeSpace_coe
      let F : restriction O → H := fun p => p.1.2 + Complex.I • p.1.1
      have hF : ∀ p q : restriction O, position (p.1.1 - q.1.1) (p.1.2 - q.1.2) ∧
          F p - F q = (p.1.2 - q.1.2) + Complex.I • (p.1.1 - q.1.1) := by
        intro p q
        refine ⟨pos_sub p.2.2 q.2.2, ?_⟩
        simp only [F, smul_sub]; abel
      have hanti : AntilipschitzWith 2 F := by
        refine AntilipschitzWith.of_le_mul_dist fun p q => ?_
        obtain ⟨hp, he⟩ := hF p q
        rw [Subtype.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm, he]
        have a1 := norm_le hp
        have a2 : ‖p.1.2 - q.1.2‖ ≤ ‖(p.1.2 - q.1.2) + Complex.I • (p.1.1 - q.1.1)‖ +
            ‖p.1.1 - q.1.1‖ := by
          have := norm_sub_le ((p.1.2 - q.1.2) + Complex.I • (p.1.1 - q.1.1))
            (Complex.I • (p.1.1 - q.1.1))
          rw [add_sub_cancel_right, norm_smul, Complex.norm_I, one_mul] at this
          exact this
        push_cast
        refine max_le ?_ ?_ <;> linarith [norm_nonneg ((p.1.2 - q.1.2) + Complex.I • (p.1.1 - q.1.1))]
      have hlip : LipschitzWith 2 F := by
        refine LipschitzWith.of_dist_le_mul fun p q => ?_
        obtain ⟨hp, he⟩ := hF p q
        rw [Subtype.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm, he]
        have := norm_add_le (p.1.2 - q.1.2) (Complex.I • (p.1.1 - q.1.1))
        rw [norm_smul, Complex.norm_I, one_mul] at this
        push_cast
        linarith [le_max_left ‖p.1.1 - q.1.1‖ ‖p.1.2 - q.1.2‖,
          le_max_right ‖p.1.1 - q.1.1‖ ‖p.1.2 - q.1.2‖]
      have hr := hanti.isClosed_range hlip.uniformContinuous
      have : Set.range F = (R : Set H) := by
        ext y
        constructor
        · rintro ⟨⟨⟨x, z⟩, hx, hz⟩, rfl⟩
          exact ⟨x, z, hx, hz, rfl⟩
        · rintro ⟨x, z, hx, hz, rfl⟩
          exact ⟨⟨(x, z), hx, hz⟩, rfl⟩
      rw [← this]; exact hr
    haveI : IsClosed (R : Set H) := hRc
    haveI : CompleteSpace R := IsClosed.completeSpace_coe
    have hRO : ∀ r ∈ R, r ∈ O := by
      rintro _ ⟨x, z, hx, hz, rfl⟩
      exact O.add_mem (memO x z hx hz) (O.smul_mem _ hx)
    have hsub : (O.topologicalClosure : Set H) ⊆ O := by
      intro y hy
      obtain ⟨r, hr, s, hs, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := R) y
      have hrO := hRO r hr
      have hscl : s ∈ O.topologicalClosure := by
        have := (O.topologicalClosure).sub_mem hy (O.le_topologicalClosure hrO)
        simpa using this
      have hadj : (s, Complex.I • s) ∈ adjGraph O := by
        refine ⟨hscl, (O.topologicalClosure).smul_mem _ hscl, ?_⟩
        rintro ⟨w1, w2⟩ ⟨hw1, hw2⟩
        have h0 := (Submodule.mem_orthogonal R s).1 hs (w2 + Complex.I • w1)
          ⟨w1, w2, hw1, hw2, rfl⟩
        rw [inner_add_left, inner_smul_left, Complex.conj_I] at h0
        show ⟪w2, s⟫_ℂ = ⟪w1, Complex.I • s⟫_ℂ
        rw [inner_smul_right]
        linear_combination h0
      rw [← heq] at hadj
      obtain ⟨_, hpos⟩ := hadj
      have hs0 : s = 0 := by
        apply Lp.ext
        filter_upwards [hpos, Lp.coeFn_smul Complex.I s, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)]
          with t a b c
        rw [c]
        rw [b, Pi.smul_apply, smul_eq_mul] at a
        have hne : (t : ℂ) - Complex.I ≠ 0 := by
          intro h
          have := congrArg Complex.im h
          simp at this
        have : ((t : ℂ) - Complex.I) * s t = 0 := by linear_combination -a
        simpa [hne] using this
      rw [hs0, add_zero]; exact hrO
    rw [← closure_subset_iff_isClosed, ← Submodule.topologicalClosure_coe]
    exact hsub
  · intro hcl
    have hC : O.topologicalClosure = O := hcl.submodule_topologicalClosure_eq
    refine Set.Subset.antisymm sub1 ?_
    rintro ⟨z1, z2⟩ ⟨h1, h2, h3⟩
    rw [hC] at h1 h2
    obtain ⟨g, hg, hpg⟩ := P1 z1 h1
    have hzero : z2 - g = 0 := by
      have hd : z2 - g ∈ O := O.sub_mem h2 hg
      obtain ⟨w2, _, hw2⟩ := P1 (z2 - g) hd
      have e1 := h3 (z2 - g, w2) ⟨hd, hw2⟩
      have e2 := pos_symm hw2 hpg
      have : ⟪z2 - g, z2 - g⟫_ℂ = 0 := by
        rw [inner_sub_right]
        simp only at e1
        rw [← e1, ← e2, sub_self]
      exact inner_self_eq_zero.1 this
    rw [sub_eq_zero] at hzero
    exact ⟨h1, hzero ▸ hpg⟩

end OMA.X82257

theorem OMA.solution : type_of% @OMA.S_mo_82257.main := by
  intro D hD
  exact ⟨OMA.X82257.part1 D hD, OMA.X82257.part2 D hD, OMA.X82257.part3 D hD⟩
