import OMAReductions.R_Erdos352_erdos_352_R2
import Mathlib


/-!
# Crux lemmas for `Erdos352.erdos_352.R2.H1`

Standalone support file.  `D p q r` is twice the signed area of the triangle
`p q r`.  The main result `D_ne_two_convexHull_union` says that if two convex
sets meet, and an affine function misses the value `2` on each of them, then
it also misses `2` on the convex hull of their union: the common point forces
the two sides of `2` to agree.  `D_ne_two_merge` iterates this in the three
arguments of `D`.
-/

open Set
open scoped Convex

namespace Erdos352Crux

/-- Twice the signed area of the triangle with vertices `p`, `q`, `r`. -/
def D (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

lemma D_affine_left (a b q r : ℝ × ℝ) (u v : ℝ) (huv : u + v = 1) :
    D (u • a + v • b) q r = u * D a q r + v * D b q r := by
  have hv : v = 1 - u := by linarith
  subst v
  simp [D]
  ring

lemma D_affine_mid (p a b r : ℝ × ℝ) (u v : ℝ) (huv : u + v = 1) :
    D p (u • a + v • b) r = u * D p a r + v * D p b r := by
  have hv : v = 1 - u := by linarith
  subst v
  simp [D]
  ring

lemma D_affine_right (p q a b : ℝ × ℝ) (u v : ℝ) (huv : u + v = 1) :
    D p q (u • a + v • b) = u * D p q a + v * D p q b := by
  have hv : v = 1 - u := by linarith
  subst v
  simp [D]
  ring

lemma continuous_D_left (q r : ℝ × ℝ) : Continuous (fun p => D p q r) := by
  unfold D
  fun_prop

lemma continuous_D_mid (p r : ℝ × ℝ) : Continuous (fun q => D p q r) := by
  unfold D
  fun_prop

lemma continuous_D_right (p q : ℝ × ℝ) : Continuous (fun r => D p q r) := by
  unfold D
  fun_prop

/-- On a preconnected set, an affine-in-the-relevant-variable continuous
function which misses `2` and is below `2` at one point is below `2` everywhere. -/
lemma lt_two_of_isPreconnected_of_lt_two
    {A : Set (ℝ × ℝ)} (hA : IsPreconnected A) {f : (ℝ × ℝ) → ℝ}
    (hf : ContinuousOn f A) (havoid : ∀ x ∈ A, f x ≠ 2)
    {a m : ℝ × ℝ} (ha : a ∈ A) (hm : m ∈ A) (hm2 : f m < 2) : f a < 2 := by
  rcases lt_or_gt_of_ne (havoid a ha) with h | h
  · exact h
  · exfalso
    obtain ⟨c, hc, hc2⟩ := hA.intermediate_value hm ha hf
      (show (2 : ℝ) ∈ Set.Icc (f m) (f a) from ⟨hm2.le, h.le⟩)
    exact havoid c hc hc2

/-- The `> 2` companion of `lt_two_of_isPreconnected_of_lt_two`. -/
lemma gt_two_of_isPreconnected_of_gt_two
    {A : Set (ℝ × ℝ)} (hA : IsPreconnected A) {f : (ℝ × ℝ) → ℝ}
    (hf : ContinuousOn f A) (havoid : ∀ x ∈ A, f x ≠ 2)
    {a m : ℝ × ℝ} (ha : a ∈ A) (hm : m ∈ A) (hm2 : 2 < f m) : 2 < f a := by
  rcases lt_or_gt_of_ne (havoid a ha) with h | h
  · exfalso
    obtain ⟨c, hc, hc2⟩ := hA.intermediate_value ha hm hf
      (show (2 : ℝ) ∈ Set.Icc (f a) (f m) from ⟨h.le, hm2.le⟩)
    exact havoid c hc hc2
  · exact h

/-- A convex combination of two values strictly below `2` is strictly below `2`. -/
lemma combo_lt_two {a b u v : ℝ} (ha : a < 2) (hb : b < 2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) : u * a + v * b < 2 := by
  have h := (convex_Iio (2 : ℝ)) ha hb hu hv huv
  simpa [smul_eq_mul] using h

/-- A convex combination of two values strictly above `2` is strictly above `2`. -/
lemma two_lt_combo {a b u v : ℝ} (ha : 2 < a) (hb : 2 < b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) : 2 < u * a + v * b := by
  have h := (convex_Ioi (2 : ℝ)) ha hb hu hv huv
  simpa [smul_eq_mul] using h

/-- **Side constancy on intersecting convex sets.**
If `A` and `B` are convex and meet, and `f` is continuous and affine on
segments, then `f` misses `2` on `convexHull (A ∪ B)` whenever it misses `2`
on both `A` and `B`.  The common point of `A` and `B` prevents the two images
from lying on opposite sides of `2`. -/
lemma ne_two_convexHull_union_of_affine
    {A B : Set (ℝ × ℝ)} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty) (hAB : (A ∩ B).Nonempty)
    {f : (ℝ × ℝ) → ℝ} (hf : Continuous f)
    (hf_affine : ∀ a b : (ℝ × ℝ), ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 →
      f (u • a + v • b) = u * f a + v * f b)
    (hA2 : ∀ a ∈ A, f a ≠ 2) (hB2 : ∀ b ∈ B, f b ≠ 2)
    {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ (A ∪ B)) : f x ≠ 2 := by
  rw [hA.convexHull_union hB hA0 hB0, mem_convexJoin] at hx
  obtain ⟨a, ha, b, hb, hxseg⟩ := hx
  obtain ⟨m, hmA, hmB⟩ := hAB
  have hm2 : f m ≠ 2 := hA2 m hmA
  rcases lt_or_gt_of_ne hm2 with hm_lt | hm_gt
  · have ha2 : f a < 2 :=
      lt_two_of_isPreconnected_of_lt_two hA.isPreconnected hf.continuousOn hA2 ha hmA hm_lt
    have hb2 : f b < 2 :=
      lt_two_of_isPreconnected_of_lt_two hB.isPreconnected hf.continuousOn hB2 hb hmB hm_lt
    rcases hxseg with ⟨u, v, hu, hv, huv, rfl⟩
    rw [hf_affine a b u v hu hv huv]
    exact (combo_lt_two ha2 hb2 hu hv huv).ne
  · have ha2 : 2 < f a :=
      gt_two_of_isPreconnected_of_gt_two hA.isPreconnected hf.continuousOn hA2 ha hmA hm_gt
    have hb2 : 2 < f b :=
      gt_two_of_isPreconnected_of_gt_two hB.isPreconnected hf.continuousOn hB2 hb hmB hm_gt
    rcases hxseg with ⟨u, v, hu, hv, huv, rfl⟩
    rw [hf_affine a b u v hu hv huv]
    exact (two_lt_combo ha2 hb2 hu hv huv).ne'

/-- **The merge crux for `D`, first argument.**
Two intersecting hulls can be replaced by the hull of their union without
creating a value `D · q r = 2`, provided the value was absent on both hulls. -/
lemma D_ne_two_convexHull_union_left
    {s t : Set (ℝ × ℝ)} (hs : s.Nonempty) (ht : t.Nonempty)
    (hAB : ((convexHull ℝ s) ∩ (convexHull ℝ t)).Nonempty)
    (q r : ℝ × ℝ)
    (hs2 : ∀ a ∈ convexHull ℝ s, D a q r ≠ 2)
    (ht2 : ∀ b ∈ convexHull ℝ t, D b q r ≠ 2)
    {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ (s ∪ t)) : D x q r ≠ 2 := by
  have hsub : convexHull ℝ (s ∪ t) =
      convexHull ℝ ((convexHull ℝ s) ∪ (convexHull ℝ t)) := by
    rw [convexHull_convexHull_union_left, convexHull_convexHull_union_right]
  rw [hsub] at hx
  exact ne_two_convexHull_union_of_affine
    (convex_convexHull ℝ s) (convex_convexHull ℝ t)
    (hs.convexHull) (ht.convexHull) hAB
    (continuous_D_left q r) (fun a b u v _ _ huv => D_affine_left a b q r u v huv)
    hs2 ht2 hx

/-- The middle-argument form of `D_ne_two_convexHull_union_left`. -/
lemma D_ne_two_convexHull_union_mid
    {s t : Set (ℝ × ℝ)} (hs : s.Nonempty) (ht : t.Nonempty)
    (hAB : ((convexHull ℝ s) ∩ (convexHull ℝ t)).Nonempty)
    (p r : ℝ × ℝ)
    (hs2 : ∀ a ∈ convexHull ℝ s, D p a r ≠ 2)
    (ht2 : ∀ b ∈ convexHull ℝ t, D p b r ≠ 2)
    {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ (s ∪ t)) : D p x r ≠ 2 := by
  have hsub : convexHull ℝ (s ∪ t) =
      convexHull ℝ ((convexHull ℝ s) ∪ (convexHull ℝ t)) := by
    rw [convexHull_convexHull_union_left, convexHull_convexHull_union_right]
  rw [hsub] at hx
  exact ne_two_convexHull_union_of_affine
    (convex_convexHull ℝ s) (convex_convexHull ℝ t)
    (hs.convexHull) (ht.convexHull) hAB
    (continuous_D_mid p r) (fun a b u v _ _ huv => D_affine_mid p a b r u v huv)
    hs2 ht2 hx

/-- The right-argument form of `D_ne_two_convexHull_union_left`. -/
lemma D_ne_two_convexHull_union_right
    {s t : Set (ℝ × ℝ)} (hs : s.Nonempty) (ht : t.Nonempty)
    (hAB : ((convexHull ℝ s) ∩ (convexHull ℝ t)).Nonempty)
    (p q : ℝ × ℝ)
    (hs2 : ∀ a ∈ convexHull ℝ s, D p q a ≠ 2)
    (ht2 : ∀ b ∈ convexHull ℝ t, D p q b ≠ 2)
    {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ (s ∪ t)) : D p q x ≠ 2 := by
  have hsub : convexHull ℝ (s ∪ t) =
      convexHull ℝ ((convexHull ℝ s) ∪ (convexHull ℝ t)) := by
    rw [convexHull_convexHull_union_left, convexHull_convexHull_union_right]
  rw [hsub] at hx
  exact ne_two_convexHull_union_of_affine
    (convex_convexHull ℝ s) (convex_convexHull ℝ t)
    (hs.convexHull) (ht.convexHull) hAB
    (continuous_D_right p q) (fun a b u v _ _ huv => D_affine_right p q a b u v huv)
    hs2 ht2 hx

/-- **Component-chaining corollary (two links).**
If `A` meets `B` and `B` meets `C`, then avoidance on the three convex sets
extends to the convex hull of `A ∪ B ∪ C`.  Iterating this along a chain of
intersecting hulls gives avoidance on the whole connected component. -/
lemma ne_two_convexHull_union_chain3
    {A B C : Set (ℝ × ℝ)} (hA : Convex ℝ A) (hB : Convex ℝ B) (hC : Convex ℝ C)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty) (hC0 : C.Nonempty)
    (hAB : (A ∩ B).Nonempty) (hBC : (B ∩ C).Nonempty)
    {f : (ℝ × ℝ) → ℝ} (hf : Continuous f)
    (hf_affine : ∀ a b : (ℝ × ℝ), ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 →
      f (u • a + v • b) = u * f a + v * f b)
    (hA2 : ∀ a ∈ A, f a ≠ 2) (hB2 : ∀ b ∈ B, f b ≠ 2)
    (hC2 : ∀ c ∈ C, f c ≠ 2)
    {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ (A ∪ B ∪ C)) : f x ≠ 2 := by
  have hAB2 : ∀ y ∈ convexHull ℝ (A ∪ B), f y ≠ 2 := by
    intro y hy
    exact ne_two_convexHull_union_of_affine hA hB hA0 hB0 hAB hf hf_affine
      hA2 hB2 hy
  have hB_sub : B ⊆ convexHull ℝ (A ∪ B) :=
    fun _ hb => subset_convexHull ℝ (A ∪ B) (Or.inr hb)
  obtain ⟨b, hbB, hbC⟩ := hBC
  have hAB_C : (convexHull ℝ (A ∪ B) ∩ C).Nonempty :=
    ⟨b, hB_sub hbB, hbC⟩
  have hAB0 : (convexHull ℝ (A ∪ B)).Nonempty :=
    hA0.convexHull.mono (convexHull_mono Set.subset_union_left)
  have hfinal : ∀ y ∈ convexHull ℝ (convexHull ℝ (A ∪ B) ∪ C), f y ≠ 2 := by
    intro y hy
    exact ne_two_convexHull_union_of_affine (convex_convexHull ℝ (A ∪ B)) hC
      hAB0 hC0 hAB_C hf hf_affine hAB2 hC2 hy
  apply hfinal x
  simpa only [convexHull_convexHull_union_left] using hx

/-- **Merge preservation, component form.**
Let `W` be a union of other hulls.  If the filled union `W ∪ hull s ∪ hull t`
contains no `D = 2` triangle and `hull s` meets `hull t`, then the filled union
with `s` and `t` merged into `s ∪ t` still contains no `D = 2` triangle.
This is the one-merge step needed for the `#F` descent in `R2.H1`. -/
lemma D_ne_two_merge
    {s t : Set (ℝ × ℝ)} (hs : s.Nonempty) (ht : t.Nonempty)
    (hAB : ((convexHull ℝ s) ∩ (convexHull ℝ t)).Nonempty)
    {W : Set (ℝ × ℝ)}
    (hold : ∀ p ∈ W ∪ convexHull ℝ s ∪ convexHull ℝ t,
      ∀ q ∈ W ∪ convexHull ℝ s ∪ convexHull ℝ t,
      ∀ r ∈ W ∪ convexHull ℝ s ∪ convexHull ℝ t, D p q r ≠ 2)
    {p q r : ℝ × ℝ}
    (hp : p ∈ W ∪ convexHull ℝ (s ∪ t))
    (hq : q ∈ W ∪ convexHull ℝ (s ∪ t))
    (hr : r ∈ W ∪ convexHull ℝ (s ∪ t)) : D p q r ≠ 2 := by
  let old : Set (ℝ × ℝ) := W ∪ convexHull ℝ s ∪ convexHull ℝ t
  let new : Set (ℝ × ℝ) := W ∪ convexHull ℝ (s ∪ t)
  change (∀ p ∈ old, ∀ q ∈ old, ∀ r ∈ old, D p q r ≠ 2) at hold
  change p ∈ new at hp
  change q ∈ new at hq
  change r ∈ new at hr
  have hW : W ⊆ old := by
    intro x hx
    exact Or.inl (Or.inl hx)
  have hs' : convexHull ℝ s ⊆ old := by
    intro x hx
    exact Or.inl (Or.inr hx)
  have ht' : convexHull ℝ t ⊆ old := by
    intro x hx
    exact Or.inr hx
  -- Extend from the old filled union to the merged hull in the first argument.
  have hleft : ∀ p ∈ new, ∀ q ∈ old, ∀ r ∈ old, D p q r ≠ 2 := by
    intro p hp q hq r hr
    rcases hp with hpW | hpM
    · exact hold p (hW hpW) q hq r hr
    · exact D_ne_two_convexHull_union_left hs ht hAB q r
        (fun a ha => hold a (hs' ha) q hq r hr)
        (fun b hb => hold b (ht' hb) q hq r hr) hpM
  -- Then extend in the second argument.
  have hmid : ∀ p ∈ new, ∀ q ∈ new, ∀ r ∈ old, D p q r ≠ 2 := by
    intro p hp q hq r hr
    rcases hq with hqW | hqM
    · exact hleft p hp q (hW hqW) r hr
    · exact D_ne_two_convexHull_union_mid hs ht hAB p r
        (fun a ha => hleft p hp a (hs' ha) r hr)
        (fun b hb => hleft p hp b (ht' hb) r hr) hqM
  -- Finally extend in the third argument.
  have hright : ∀ p ∈ new, ∀ q ∈ new, ∀ r ∈ new, D p q r ≠ 2 := by
    intro p hp q hq r hr
    rcases hr with hrW | hrM
    · exact hmid p hp q hq r (hW hrW)
    · exact D_ne_two_convexHull_union_right hs ht hAB p q
        (fun a ha => hmid p hp q hq a (hs' ha))
        (fun b hb => hmid p hp q hq b (ht' hb)) hrM
  exact hright p hp q hq r hr

end Erdos352Crux

namespace Erdos352Crux

open Set

/-- The filled union of the convex hulls of a finite family of finite pieces. -/
def U (F : Finset (Finset (ℝ × ℝ))) : Set (ℝ × ℝ) :=
  {p | ∃ s ∈ F, p ∈ convexHull ℝ (s : Set (ℝ × ℝ))}

lemma U_mono {F G : Finset (Finset (ℝ × ℝ))} (h : F ⊆ G) : U F ⊆ U G := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := hx
  exact ⟨s, h hs, hxs⟩

lemma U_insert (a : Finset (ℝ × ℝ)) (F : Finset (Finset (ℝ × ℝ))) :
    U (insert a F) = convexHull ℝ (a : Set (ℝ × ℝ)) ∪ U F := by
  ext x
  constructor
  · rintro ⟨s, hs, hxs⟩
    rcases Finset.mem_insert.mp hs with hsa | hs
    · subst s
      exact Or.inl hxs
    · exact Or.inr ⟨s, hs, hxs⟩
  · rintro (hx | ⟨s, hs, hxs⟩)
    · exact ⟨a, Finset.mem_insert_self _ _, hx⟩
    · exact ⟨s, Finset.mem_insert_of_mem hs, hxs⟩

/-- The finite-family merge theorem: repeatedly replace two intersecting
pieces by their union until all pieces have pairwise disjoint hulls. -/
theorem H1_proof : OMA.R_Erdos352_erdos_352_R2.H1 := by
  classical
  change ∀ F : Finset (Finset (ℝ × ℝ)),
    (∀ p ∈ U F, ∀ q ∈ U F, ∀ r ∈ U F, D p q r ≠ 2) →
    ∃ T : Finset (Finset (ℝ × ℝ)), U F ⊆ U T ∧
      (∀ s ∈ T, ∀ t ∈ T, s ≠ t →
        Disjoint (convexHull ℝ (s : Set (ℝ × ℝ))) (convexHull ℝ (t : Set (ℝ × ℝ)))) ∧
      (∀ p ∈ U T, ∀ q ∈ U T, ∀ r ∈ U T, D p q r ≠ 2)
  have main : ∀ n : ℕ, ∀ F : Finset (Finset (ℝ × ℝ)), F.card = n →
      (∀ p ∈ U F, ∀ q ∈ U F, ∀ r ∈ U F, D p q r ≠ 2) →
      ∃ T : Finset (Finset (ℝ × ℝ)), U F ⊆ U T ∧
        (∀ s ∈ T, ∀ t ∈ T, s ≠ t →
          Disjoint (convexHull ℝ (s : Set (ℝ × ℝ))) (convexHull ℝ (t : Set (ℝ × ℝ)))) ∧
        (∀ p ∈ U T, ∀ q ∈ U T, ∀ r ∈ U T, D p q r ≠ 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro F hcard havoid
      by_cases hdisj : ∀ s ∈ F, ∀ t ∈ F, s ≠ t →
          Disjoint (convexHull ℝ (s : Set (ℝ × ℝ))) (convexHull ℝ (t : Set (ℝ × ℝ)))
      · exact ⟨F, Subset.rfl, hdisj, havoid⟩
      · push_neg at hdisj
        obtain ⟨s, hs, t, ht, hst, hnot⟩ := hdisj
        have hAB : ((convexHull ℝ (s : Set (ℝ × ℝ))) ∩
            (convexHull ℝ (t : Set (ℝ × ℝ)))).Nonempty :=
          Set.not_disjoint_iff_nonempty_inter.mp hnot
        have hsne : (s : Set (ℝ × ℝ)).Nonempty := by
          obtain ⟨m, hms, _⟩ := hAB
          by_contra h
          rw [Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty] at hms
          exact hms
        have htne : (t : Set (ℝ × ℝ)).Nonempty := by
          obtain ⟨m, _, hmt⟩ := hAB
          by_contra h
          rw [Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty] at hmt
          exact hmt
        let G : Finset (Finset (ℝ × ℝ)) := (F.erase s).erase t
        let F' : Finset (Finset (ℝ × ℝ)) := insert (s ∪ t) G
        have ht_erase : t ∈ F.erase s :=
          Finset.mem_erase.mpr ⟨Ne.symm hst, ht⟩
        have hGcard : G.card + 2 = F.card := by
          have h₁ : G.card + 1 = (F.erase s).card := by
            dsimp only [G]
            exact Finset.card_erase_add_one ht_erase
          have h₂ : (F.erase s).card + 1 = F.card :=
            Finset.card_erase_add_one hs
          omega
        have hF'card : F'.card < F.card := by
          have hle : F'.card ≤ G.card + 1 := Finset.card_insert_le _ _
          omega
        have hFG : F = insert s (insert t G) := by
          dsimp only [G]
          rw [Finset.insert_erase ht_erase, Finset.insert_erase hs]
        have hGsub : G ⊆ F := by
          intro u hu
          have h₁ : u ∈ F.erase s := (Finset.erase_subset t (F.erase s)) hu
          exact (Finset.erase_subset s F) h₁
        have hUG : U G ⊆ U F := U_mono hGsub
        have hsU : convexHull ℝ (s : Set (ℝ × ℝ)) ⊆ U F := by
          intro x hx
          exact ⟨s, hs, hx⟩
        have htU : convexHull ℝ (t : Set (ℝ × ℝ)) ⊆ U F := by
          intro x hx
          exact ⟨t, ht, hx⟩
        have hold : ∀ p ∈ U G ∪ convexHull ℝ (s : Set (ℝ × ℝ)) ∪
              convexHull ℝ (t : Set (ℝ × ℝ)),
            ∀ q ∈ U G ∪ convexHull ℝ (s : Set (ℝ × ℝ)) ∪
              convexHull ℝ (t : Set (ℝ × ℝ)),
            ∀ r ∈ U G ∪ convexHull ℝ (s : Set (ℝ × ℝ)) ∪
              convexHull ℝ (t : Set (ℝ × ℝ)), D p q r ≠ 2 := by
          have hsub : U G ∪ convexHull ℝ (s : Set (ℝ × ℝ)) ∪
              convexHull ℝ (t : Set (ℝ × ℝ)) ⊆ U F :=
            Set.union_subset (Set.union_subset hUG hsU) htU
          intro p hp q hq r hr
          exact havoid p (hsub hp) q (hsub hq) r (hsub hr)
        have hnewEq : U G ∪ convexHull ℝ ((s : Set (ℝ × ℝ)) ∪ (t : Set (ℝ × ℝ))) = U F' := by
          apply Set.Subset.antisymm
          · intro x hx
            rcases hx with hx | hx
            · exact U_mono (Finset.subset_insert (s ∪ t) G) hx
            · refine ⟨s ∪ t, Finset.mem_insert_self _ _, ?_⟩
              simpa only [Finset.coe_union] using hx
          · intro x hx
            obtain ⟨u, hu, hxu⟩ := hx
            rcases Finset.mem_insert.mp hu with huEq | huG
            · subst u
              exact Or.inr (by simpa only [Finset.coe_union] using hxu)
            · exact Or.inl ⟨u, huG, hxu⟩
        have havoid' : ∀ p ∈ U F', ∀ q ∈ U F', ∀ r ∈ U F', D p q r ≠ 2 := by
          have hmerge : ∀ {p q r : ℝ × ℝ},
              p ∈ U G ∪ convexHull ℝ ((s : Set (ℝ × ℝ)) ∪ (t : Set (ℝ × ℝ))) →
              q ∈ U G ∪ convexHull ℝ ((s : Set (ℝ × ℝ)) ∪ (t : Set (ℝ × ℝ))) →
              r ∈ U G ∪ convexHull ℝ ((s : Set (ℝ × ℝ)) ∪ (t : Set (ℝ × ℝ))) →
              D p q r ≠ 2 :=
            D_ne_two_merge hsne htne hAB (W := U G) hold
          rw [← hnewEq]
          intro p hp q hq r hr
          exact hmerge hp hq hr
        have hsubFF' : U F ⊆ U F' := by
          intro x hx
          obtain ⟨u, huF, hxu⟩ := hx
          have huFG : u ∈ insert s (insert t G) := hFG ▸ huF
          rcases Finset.mem_insert.mp huFG with huEq | hu'
          · subst u
            refine ⟨s ∪ t, Finset.mem_insert_self _ _, ?_⟩
            apply convexHull_mono _ hxu
            rw [Finset.coe_union]
            exact Set.subset_union_left
          · rcases Finset.mem_insert.mp hu' with huEq | huG
            · subst u
              refine ⟨s ∪ t, Finset.mem_insert_self _ _, ?_⟩
              apply convexHull_mono _ hxu
              rw [Finset.coe_union]
              exact Set.subset_union_right
            · exact ⟨u, Finset.mem_insert_of_mem huG, hxu⟩
        obtain ⟨T, hFT, hTdisj, hTavoid⟩ :=
          ih F'.card (hcard ▸ hF'card) F' rfl havoid'
        exact ⟨T, hsubFF'.trans hFT, hTdisj, hTavoid⟩
  intro F havoid
  exact main F.card F rfl havoid

end Erdos352Crux
theorem OMA.solution : OMA.R_Erdos352_erdos_352_R2.H1 := Erdos352Crux.H1_proof
