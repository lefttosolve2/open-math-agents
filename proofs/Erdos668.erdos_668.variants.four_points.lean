import FormalConjectures.ErdosProblems.«668»

/-!
Erdos 668, four points. The rhombus R = {e w, e 0, e 1, e w'} (two unit equilateral triangles; e : C -> R2 is the
standard isometry, w = 1/2 + i sqrt3/2) has card 4 and five unit pairs. For |S| = 4, having at least five unit pairs
means the non-unit off-diagonal pairs lie in some singleton {s(s, t)} (lemma C). Two distinct points u, v of S outside
{s, t} are then at unit distance from every other point of S; the complex rigid motion z -> u + (v - u) z (a rotation and a
translation, conjugated by e) sends 0, 1 to u, v, every other point of S lands on e w or e w' (lemma Q),
so S is inside the image of R and equal to it by cardinality. unitDistNum is isometry invariant, so every 4-set has
at most max 5 and unitDistNum R unit pairs, giving unitDistNum R = maxUnitDistances 4 and the characterization.
Reused from the incumbent proof (credited there to @TheWaler): the overall strategy (rhombus reference set, rigid
motion fixing a unit pair, isometry invariance, sSup comparison against 5 without computing the maximum), and the
Sym2.out distance lemma D.
-/

namespace Q77

open Erdos668 Erdos90
open scoped EuclideanGeometry

noncomputable def e : ℂ ≃ᵢ ℝ² := Complex.orthonormalBasisOneI.repr.toIsometryEquiv

noncomputable def w : ℂ := ⟨1 / 2, √3 / 2⟩

noncomputable def w' : ℂ := ⟨1 / 2, -(√3 / 2)⟩

noncomputable def R : Finset ℝ² := {e w, e 0, e 1, e w'}

lemma N (z y : ℂ) : dist (e z) (e y) = 1 ↔ (z.re - y.re) ^ 2 + (z.im - y.im) ^ 2 = 1 := by
  rw [e.dist_eq, Complex.dist_eq_re_im, Real.sqrt_eq_one]

lemma D (a b : ℝ²) : dist (s(a, b)).out.1 (s(a, b)).out.2 = dist a b := by
  have h : s((s(a, b)).out.1, (s(a, b)).out.2) = s(a, b) := Quot.out_eq _
  rcases Sym2.eq_iff.1 h with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rw [h, h', dist_comm]

lemma Q (x : ℝ²) (h0 : dist (e 0) x = 1) (h1 : dist (e 1) x = 1) : x = e w ∨ x = e w' := by
  obtain ⟨z, rfl⟩ := e.surjective x
  simp [N] at h0 h1
  have hr : z.re = 1 / 2 := by linear_combination (h0 - h1) / 2
  simpa [w, w', Complex.ext_iff, hr] using sq_eq_sq_iff_eq_or_eq_neg.1
    (by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)] : z.im ^ 2 = (√3 / 2) ^ 2)

lemma M (u v : ℝ²) (h : dist u v = 1) : ∃ f : ℝ² ≃ᵢ ℝ², f (e 0) = u ∧ f (e 1) = v :=
  ⟨e.symm.trans ((rotation ⟨e.symm v - e.symm u, mem_sphere_zero_iff_norm.2 (by
    rw [← dist_eq_norm, e.symm.dist_eq, dist_comm, h])⟩).toIsometryEquiv.trans
    ((IsometryEquiv.addLeft (e.symm u)).trans e)), by simp, by simp; erw [rotation_apply]; simp⟩

lemma C (S : Finset ℝ²) (hS : S.card = 4) : 5 ≤ unitDistNum S ↔
    ∃ p, (S.offDiag.image Sym2.mk.uncurry).filter (fun p => ¬dist p.out.1 p.out.2 = 1) ⊆ {p} := by
  have := Finset.card_filter_add_card_filter_not (s := S.offDiag.image Sym2.mk.uncurry)
    fun p : Sym2 ℝ² => dist p.out.1 p.out.2 = 1
  rw [Sym2.card_image_offDiag, hS, Nat.choose_two_right] at this
  rw [← Finset.card_le_one_iff_subset_singleton, unitDistNum,
    show S.sym2.filter (fun p => dist p.out.1 p.out.2 = 1) =
    (S.offDiag.image Sym2.mk.uncurry).filter fun p => dist p.out.1 p.out.2 = 1 by
      ext p
      induction p
      simp [D]
      aesop]
  omega

lemma I (f : ℝ² ≃ᵢ ℝ²) (B : Finset ℝ²) (h : f '' {e w, e 0, e 1, e w'} = B) :
    unitDistNum B = unitDistNum R := by
  obtain rfl : B = R.image f := Finset.coe_injective (by simp [← h, R, Set.image_insert_eq])
  rw [unitDistNum, unitDistNum, Finset.sym2_image, Finset.filter_image,
    Finset.card_image_of_injective _ (Sym2.map.injective f.injective)]
  congr 1
  refine Finset.filter_congr fun p _ => ?_
  induction p
  simp [D, f.dist_eq]

lemma G (S : Finset ℝ²) (hS : S.card = 4) (h5 : 5 ≤ unitDistNum S) :
    ∃ f : ℝ² ≃ᵢ ℝ², f '' {e w, e 0, e 1, e w'} = S := by
  obtain ⟨⟨s, t⟩, hp⟩ := (C S hS).1 h5
  have H : ∀ a ∈ S \ {s, t}, ∀ b ∈ S, a = b ∨ dist a b = 1 := fun a ha b hb => by
    by_contra! h
    have := @hp s(a, b) (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _
      (Finset.mem_offDiag.2 ⟨(Finset.mem_sdiff.1 ha).1, hb, h.1⟩), by rw [D]; exact h.2⟩)
    aesop
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1
    (by grind [Finset.le_card_sdiff, Finset.card_le_two] : 1 < (S \ {s, t}).card)
  obtain ⟨f, rfl, rfl⟩ := M _ _ ((H _ hu _ (Finset.mem_sdiff.1 hv).1).resolve_left huv)
  have : S ⊆ R.image f := fun x hx => by
    obtain ⟨y, rfl⟩ := f.surjective x
    have := Q y
    have := H _ hu _ hx
    have := H _ hv _ hx
    simp only [f.dist_eq, f.injective.eq_iff] at *
    simp [R]
    aesop
  exact ⟨f, by rw [Finset.eq_of_subset_of_card_le this
    (hS ▸ Finset.card_image_le.trans Finset.card_le_four)]; simp [R, Set.image_insert_eq]⟩

end Q77

open Q77 Erdos668 Erdos90

theorem OMA.solution : type_of% @Erdos668.erdos_668.variants.four_points := by
  obtain ⟨d1, d2, d3, d4, d5⟩ : dist (e w) (e 0) = 1 ∧ dist (e w) (e 1) = 1 ∧
      dist (e 0) (e 1) = 1 ∧ dist (e 0) (e w') = 1 ∧ dist (e 1) (e w') = 1 := by
    norm_num [N, w, w', div_pow]
  have hR : R.card = 4 := by norm_num [R, Complex.ext_iff, w, w', CharZero.eq_neg_self_iff]
  have h5 : 5 ≤ unitDistNum R := by
    refine (C R hR).2 ⟨s(e w, e w'), fun p hp => ?_⟩
    obtain ⟨h, hd⟩ := Finset.mem_filter.1 hp
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 h
    simp [R] at hab
    rcases hab with ⟨rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl, hne⟩ <;>
      simp_all [D, dist_comm, Sym2.eq_swap]
  have hm : unitDistNum R = maxUnitDistances 4 := by
    refine le_antisymm (le_csSup (unitDistanceCounts_BddAbove 4) ⟨R, hR, rfl⟩)
      (csSup_le ⟨_, R, hR, rfl⟩ ?_)
    rintro _ ⟨S, hS, rfl⟩
    by_cases h : 5 ≤ unitDistNum S
    · exact (I _ S (G S hS h).choose_spec).le
    · omega
  exact ⟨_, _, _, _, d1, d2, d3, d4, d5, hR, fun B hB =>
    ⟨fun h => G B hB (by omega), fun ⟨f, hf⟩ => (I f B hf).trans hm⟩⟩
