import OMAReductions.R_Erdos101_erdos_101_R31
import Mathlib
namespace OMAProof97341H1
open EuclideanGeometry
open scoped Classical
lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma mem_line_iff {u v w : ℝ²} (h : u ≠ v) : w ∈ line[ℝ, u, v] ↔ ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    rw [lineMap_coord, lineMap_coord]; ring
  · intro hD
    have hne : u 0 ≠ v 0 ∨ u 1 ≠ v 1 := by
      by_contra hc; push Not at hc; exact h (r2_ext hc.1 hc.2)
    rcases hne with h0 | h1
    · have hne' : v 0 - u 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
      have hr : (w 0 - u 0) / (v 0 - u 0) * (v 0 - u 0) = w 0 - u 0 := div_mul_cancel₀ _ hne'
      refine ⟨(w 0 - u 0) / (v 0 - u 0), r2_ext ?_ ?_⟩
      · rw [lineMap_coord]; linarith
      · rw [lineMap_coord]
        apply mul_right_cancel₀ hne'
        linear_combination (v 1 - u 1) * hr - hD
    · have hne' : v 1 - u 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      have hr : (w 1 - u 1) / (v 1 - u 1) * (v 1 - u 1) = w 1 - u 1 := div_mul_cancel₀ _ hne'
      refine ⟨(w 1 - u 1) / (v 1 - u 1), r2_ext ?_ ?_⟩
      · rw [lineMap_coord]
        apply mul_right_cancel₀ hne'
        linear_combination (v 0 - u 0) * hr + hD
      · rw [lineMap_coord]; linarith

lemma line_collinear (u v : ℝ²) : Collinear ℝ (line[ℝ, u, v] : Set ℝ²) := by
  rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ u v)]
  refine ⟨v -ᵥ u, fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩

lemma cap5 {S : Finset ℝ²} (hS : NonCollinearFor 5 (S : Set ℝ²)) (P : ℝ² → Prop) [DecidablePred P]
    (hP : ∀ u v w, u ∈ S → v ∈ S → w ∈ S → P u → P v → P w → u ≠ v → ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0) :
    (S.filter P).card ≤ 4 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨G, hG, hG5⟩ := Finset.exists_subset_card_eq (show 5 ≤ (S.filter P).card by omega)
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < G.card by omega)
  have hGS : ∀ x ∈ G, x ∈ S ∧ P x := fun x hx => Finset.mem_filter.mp (hG hx)
  apply hS (G : Set ℝ²) (fun x hx => (hGS x hx).1) G.finite_toSet (by rw [Set.ncard_coe_finset, hG5])
  apply (line_collinear u v).subset
  intro w hw
  exact (mem_line_iff huv).mpr (hP u v w (hGS u hu).1 (hGS v hv).1 (hGS w hw).1 (hGS u hu).2
    (hGS v hv).2 (hGS w hw).2 huv)

lemma zero_D (α β γ : ℝ) (hab : α ≠ 0 ∨ β ≠ 0) (u v w : ℝ²) (hu : α * u 0 + β * u 1 + γ = 0)
    (hv : α * v 0 + β * v 1 + γ = 0) (hw : α * w 0 + β * w 1 + γ = 0) : ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
  have e1 : α * ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
    linear_combination (w 1 - u 1) * (hv - hu) - (v 1 - u 1) * (hw - hu)
  have e2 : β * ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
    linear_combination (v 0 - u 0) * (hw - hu) - (w 0 - u 0) * (hv - hu)
  rcases hab with h | h
  · exact (mul_eq_zero.mp e1).resolve_left h
  · exact (mul_eq_zero.mp e2).resolve_left h

lemma line_D {u v x y z : ℝ²} (huv : u ≠ v) (hx : x ∈ line[ℝ, u, v]) (hy : y ∈ line[ℝ, u, v])
    (hz : z ∈ line[ℝ, u, v]) (hxy : x ≠ y) : ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) = 0 := by
  have e : line[ℝ, x, y] = line[ℝ, u, v] := affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy
  rw [← e] at hz
  exact (mem_line_iff hxy).mp hz

lemma line_cap4 {S : Finset ℝ²} (hS : NonCollinearFor 5 (S : Set ℝ²)) {u v : ℝ²} (huv : u ≠ v) :
    (S.filter (fun x => x ∈ line[ℝ, u, v])).card ≤ 4 :=
  cap5 hS _ (fun x y z _ _ _ hx hy hz hxy => line_D huv hx hy hz hxy)

lemma l4_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := h.2
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [e, Set.ncard_coe_finset] at h2
  exact h2

lemma l4_det {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = L := by
  obtain ⟨⟨p, hp, q, hq, hpq, he⟩, -⟩ := h
  exact ⟨p, hp, q, hq, hpq, he⟩
lemma line_eq_of_two {L : AffineSubspace ℝ ℝ²} {S : Finset ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨a, -, b, -, -, he⟩ := l4_det hL
  rw [← he]
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [he]; exact hp) (by rw [he]; exact hq) hpq


theorem main : OMA.R_Erdos101_erdos_101_R31.H1 := by
  intro S B hS hB
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ ((S ×ˢ S).filter (fun pq => pq.1 1 ≠ pq.2 1)).image
      (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1)) := Infinite.exists_notMem_finset _
  let g : ℝ² → ℝ := fun p => p 0 + t * p 1
  have hg : ∀ p, g p = p 0 + t * p 1 := fun _ => rfl
  have hginj : Set.InjOn g (S : Set ℝ²) := by
    intro p hp q hq h
    rw [hg, hg] at h
    by_cases h1 : p 1 = q 1
    · have h0 : p 0 = q 0 := by rw [h1] at h; linarith
      exact r2_ext h0 h1
    · exfalso
      apply ht
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp, hq⟩, h1⟩, ?_⟩
      simp only
      have hd : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
      field_simp
      linarith
  let f : ℝ → ℝ := fun x => if hx : ∃ p ∈ S, g p = x then hx.choose 1 else 0
  have hf : ∀ p ∈ S, f (g p) = p 1 := by
    intro p hp
    have hx : ∃ p' ∈ S, g p' = g p := ⟨p, hp, rfl⟩
    show (if hx : ∃ p' ∈ S, g p' = g p then hx.choose 1 else 0) = p 1
    rw [dif_pos hx]
    obtain ⟨h1, h2⟩ := hx.choose_spec
    rw [hginj h1 hp h2]
  let X : Finset ℝ := S.image g
  -- choice of two points on each line
  let pp : AffineSubspace ℝ ℝ² → ℝ² × ℝ² := fun L =>
    if h : ∃ pq : ℝ² × ℝ², pq.1 ∈ S ∧ pq.2 ∈ S ∧ pq.1 ≠ pq.2 ∧ line[ℝ, pq.1, pq.2] = L
    then h.choose else 0
  have hpp : ∀ L ∈ B, (pp L).1 ∈ S ∧ (pp L).2 ∈ S ∧ (pp L).1 ≠ (pp L).2 ∧
      line[ℝ, (pp L).1, (pp L).2] = L := by
    intro L hL
    obtain ⟨p, hp, q, hq, hpq, he⟩ := l4_det (hB L hL)
    have h : ∃ pq : ℝ² × ℝ², pq.1 ∈ S ∧ pq.2 ∈ S ∧ pq.1 ≠ pq.2 ∧ line[ℝ, pq.1, pq.2] = L :=
      ⟨(p, q), hp, hq, hpq, he⟩
    have e : pp L = h.choose := dif_pos h
    rw [e]
    exact h.choose_spec
  let mL : AffineSubspace ℝ ℝ² → ℝ := fun L =>
    ((pp L).2 1 - (pp L).1 1) / (g (pp L).2 - g (pp L).1)
  let cL : AffineSubspace ℝ ℝ² → ℝ := fun L => (pp L).1 1 - mL L * g (pp L).1
  have kL : ∀ L ∈ B, ∀ r ∈ S, r ∈ L ↔ r 1 = mL L * g r + cL L := by
    intro L hL r hr
    obtain ⟨hp, hq, hpq, he⟩ := hpp L hL
    set p := (pp L).1
    set q := (pp L).2
    have hgd : g q - g p ≠ 0 := fun h0 => hpq (hginj hp hq (by linarith))
    have hm : mL L * (g q - g p) = q 1 - p 1 := div_mul_cancel₀ _ hgd
    have hc : cL L = p 1 - mL L * g p := rfl
    have hmem := mem_line_iff (w := r) hpq
    rw [he] at hmem
    rw [hmem, hc]
    rw [hg, hg] at hm
    rw [hg, hg]
    constructor
    · intro hD
      apply mul_left_cancel₀ hgd
      rw [hg, hg]
      linear_combination hD - (r 0 + t * r 1 - (p 0 + t * p 1)) * hm
    · intro h1
      linear_combination (q 0 + t * q 1 - (p 0 + t * p 1)) * h1 + (r 0 + t * r 1 - (p 0 + t * p 1)) * hm
  let φ : AffineSubspace ℝ ℝ² → ℝ × ℝ := fun L => (mL L, cL L)
  have hφinj : Set.InjOn φ (B : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL L' hL' h
    have hm : mL L = mL L' := congrArg Prod.fst h
    have hc : cL L = cL L' := congrArg Prod.snd h
    obtain ⟨hp, hq, hpq, he⟩ := hpp L hL
    have hpL : (pp L).1 ∈ L := by
      have := left_mem_affineSpan_pair ℝ (pp L).1 (pp L).2; rwa [he] at this
    have hqL : (pp L).2 ∈ L := by
      have := right_mem_affineSpan_pair ℝ (pp L).1 (pp L).2; rwa [he] at this
    have hpL' : (pp L).1 ∈ L' := by
      rw [kL L' hL' _ hp, ← hm, ← hc]; exact (kL L hL _ hp).mp hpL
    have hqL' : (pp L).2 ∈ L' := by
      rw [kL L' hL' _ hq, ← hm, ← hc]; exact (kL L hL _ hq).mp hqL
    rw [← line_eq_of_two (hB L hL) hpL hqL hpq, line_eq_of_two (hB L' hL') hpL' hqL' hpq]
  refine ⟨X, f, B.image φ, Finset.card_image_of_injOn hginj, Finset.card_image_of_injOn hφinj,
    ?_, ?_⟩
  · intro m c
    have hsub : X.filter (fun x => f x = m * x + c) ⊆
        (S.filter (fun r => r 1 = m * g r + c)).image g := by
      intro x hx
      obtain ⟨hxX, hxe⟩ := Finset.mem_filter.mp hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hxX
      rw [hf r hr] at hxe
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hr, hxe⟩)
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    apply cap5 hS
    intro u v w _ _ _ hu hv hw _
    have hab : -m ≠ 0 ∨ 1 - m * t ≠ 0 := by
      by_cases hm : m = 0
      · right; simp [hm]
      · left; exact neg_ne_zero.mpr hm
    rw [hg] at hu hv hw
    exact zero_D (-m) (1 - m * t) (-c) hab u v w (by linear_combination hu)
      (by linear_combination hv) (by linear_combination hw)
  · intro mc hmc
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hmc
    have heq : X.filter (fun x => f x = (φ L).1 * x + (φ L).2) = (S.filter (fun r => r ∈ L)).image g := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, X]
      constructor
      · rintro ⟨⟨r, hr, rfl⟩, hxe⟩
        rw [hf r hr] at hxe
        exact ⟨r, ⟨hr, (kL L hL r hr).mpr hxe⟩, rfl⟩
      · rintro ⟨r, ⟨hr, hrL⟩, rfl⟩
        refine ⟨⟨r, hr, rfl⟩, ?_⟩
        rw [hf r hr]
        exact (kL L hL r hr).mp hrL
    rw [heq, Finset.card_image_of_injOn (fun a ha b hb h => hginj (Finset.mem_filter.mp ha).1
      (Finset.mem_filter.mp hb).1 h)]
    exact l4_four (hB L hL)

end OMAProof97341H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R31.H1 := OMAProof97341H1.main
