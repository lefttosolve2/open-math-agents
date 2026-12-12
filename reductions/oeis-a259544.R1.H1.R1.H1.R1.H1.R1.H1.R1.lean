import OMAReductions.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1

/-!
# Eight points from tests on six positions

For a normalized increasing tuple, require only that two different
nonempty subsets supported on at most six positions have different
means. For eight points in diameter 126 this admits exceptional tuples.
The five exceptions below are genuine obstructions to using just those
tests. For each, two subsets with the same mean use seven positions in
their union. The witnesses and the final step are checked here.

The separate seven-point lemma gives the sharp value. The normalization
is inspired by @woud420's six-element reduction. The size restriction on
the support and the classification are independent of the original
growth conjecture for larger sets.
-/

namespace OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset OMA.S_oeis_a259544

/-- The exact seven-element minimum in OEIS A259544. -/
def H1 : Prop := a 7 = 75

/-- Once the smaller outer gap is put first, it is at most six. -/
def H2 : Prop :=
  ∀ x : Fin 8 → ℕ, StrictMono x → x 0 = 0 → x 7 ≤ 126 → x 1 + x 6 ≤ x 7 →
    (∀ u v : Finset (Fin 8), u.Nonempty → v.Nonempty → (u ∪ v).card ≤ 6 →
      (∑ i ∈ u, x i) * v.card = (∑ i ∈ v, x i) * u.card → u = v) →
    x 1 ≤ 6

/-- The only two possibilities with smaller outer gap at most three. -/
def H3 : Prop :=
  ∀ x : Fin 8 → ℕ, StrictMono x → x 0 = 0 → x 7 ≤ 126 → x 1 + x 6 ≤ x 7 →
    x 1 ≤ 3 →
    (∀ u v : Finset (Fin 8), u.Nonempty → v.Nonempty → (u ∪ v).card ≤ 6 →
      (∑ i ∈ u, x i) * v.card = (∑ i ∈ v, x i) * u.card → u = v) →
    x = ![0, 2, 12, 40, 92, 112, 113, 117] ∨
    x = ![0, 3, 11, 15, 41, 54, 113, 119]

/-- The other three possibilities, with smaller outer gap four to six. -/
def H4 : Prop :=
  ∀ x : Fin 8 → ℕ, StrictMono x → x 0 = 0 → x 7 ≤ 126 → x 1 + x 6 ≤ x 7 →
    4 ≤ x 1 → x 1 ≤ 6 →
    (∀ u v : Finset (Fin 8), u.Nonempty → v.Nonempty → (u ∪ v).card ≤ 6 →
      (∑ i ∈ u, x i) * v.card = (∑ i ∈ v, x i) * u.card → u = v) →
    x = ![0, 5, 38, 41, 104, 108, 114, 126] ∨
    x = ![0, 6, 15, 35, 83, 105, 115, 123] ∨
    x = ![0, 6, 49, 96, 97, 109, 112, 120]

variable {n : ℕ}

/-- Pull the distinct-means condition back along any enumeration. -/
theorem sepMap {s : Finset ℕ} (good : hasDistinctMeans s)
    (e : Fin n ↪ ℕ) (he : ∀ i, e i ∈ s) : (∀ u v : Finset (Fin n), u.Nonempty → v.Nonempty →
      (∑ i ∈ u, e i) * v.card = (∑ i ∈ v, e i) * u.card → u = v) := by
  have sub (u : Finset (Fin n)) : u.map e ⊆ s := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_map.mp ha
    exact he i
  intro u v hu hv h
  apply map_injective e
  apply good _ _ (sub u) (sub v) (map_nonempty.mpr hu) (map_nonempty.mpr hv)
  simpa only [sum_map, card_map] using h

theorem sepShift {f g : Fin n → ℕ} (good : (∀ u v : Finset (Fin n), u.Nonempty → v.Nonempty →
      (∑ i ∈ u, f i) * v.card = (∑ i ∈ v, f i) * u.card → u = v)) (c : ℕ)
    (h : ∀ i, f i = c + g i) : (∀ u v : Finset (Fin n), u.Nonempty → v.Nonempty →
      (∑ i ∈ u, g i) * v.card = (∑ i ∈ v, g i) * u.card → u = v) := by
  have shift (u : Finset (Fin n)) :
      ∑ i ∈ u, f i = u.card * c + ∑ i ∈ u, g i := by
    simp only [h, sum_add_distrib, sum_const, smul_eq_mul]
  intro u v hu hv he
  apply good u v hu hv
  rw [shift, shift, add_mul, add_mul, he]
  congr 1
  ac_rfl

theorem sepReflect {f g : Fin n → ℕ} (good : (∀ u v : Finset (Fin n), u.Nonempty → v.Nonempty →
      (∑ i ∈ u, f i) * v.card = (∑ i ∈ v, f i) * u.card → u = v)) (c : ℕ)
    (h : ∀ i, f i + g i = c) : (∀ u v : Finset (Fin n), u.Nonempty → v.Nonempty →
      (∑ i ∈ u, g i) * v.card = (∑ i ∈ v, g i) * u.card → u = v) := by
  have reflect (u : Finset (Fin n)) :
      (∑ i ∈ u, f i) + (∑ i ∈ u, g i) = u.card * c := by
    rw [← sum_add_distrib]
    simp only [h, sum_const, smul_eq_mul]
  intro u v hu hv he
  apply good u v hu hv
  apply Nat.add_right_cancel (m := (∑ i ∈ u, g i) * v.card)
  calc
    _ = u.card * c * v.card := by rw [← add_mul, reflect]
    _ = v.card * c * u.card := by ac_rfl
    _ = _ := by rw [← reflect, add_mul, he]

/-- Translate to zero and reflect if necessary to put the smaller outer
gap first. All comparisons use integer cross-products. -/
theorem normalized [NeZero n] {s : Finset ℕ} {d : ℕ} (hc : s.card = n)
    (good : hasDistinctMeans s) (bounds : ∀ i ∈ s, 0 < i ∧ i ≤ d+1) :
    ∃ x : Fin n → ℕ, (∀ u v : Finset (Fin n), u.Nonempty → v.Nonempty →
      (∑ i ∈ u, x i) * v.card = (∑ i ∈ v, x i) * u.card → u = v) ∧ x 0 = 0 ∧ StrictMono x ∧
      x (Fin.rev 0) ≤ d ∧ x 1 + x (Fin.rev 1) ≤ x (Fin.rev 0) := by
  let e := s.orderEmbOfFin hc
  have mem (i : Fin n) : e i ∈ s := s.orderEmbOfFin_mem hc i
  have lo (i : Fin n) : e 0 ≤ e i := e.monotone (Fin.zero_le i)
  have hi (i : Fin n) : e i ≤ e (Fin.rev 0) := by
    apply e.monotone
    change i.val ≤ (Fin.rev (0 : Fin n)).val
    rw [Fin.val_rev_zero, Nat.pred_eq_sub_one]
    omega
  have span : e (Fin.rev 0) - e 0 ≤ d := by
    have a := (bounds _ (mem 0)).1
    have b := (bounds _ (mem (Fin.rev 0))).2
    omega
  by_cases hp : e 1 - e 0 + (e (Fin.rev 1) - e 0) ≤ e (Fin.rev 0) - e 0
  · refine ⟨fun i => e i - e 0, ?_, Nat.sub_self _, ?_, span, hp⟩
    · exact sepShift (sepMap good e.toEmbedding mem) (e 0)
        (fun i => (Nat.add_sub_of_le (lo i)).symm)
    · intro i j hij
      have := e.strictMono hij
      have := lo i
      change e i - e 0 < e j - e 0
      omega
  · let v : Fin n ↪ ℕ := ⟨fun i => e i.rev, e.injective.comp Fin.rev_injective⟩
    refine ⟨fun i => e (Fin.rev 0) - e i.rev, ?_, Nat.sub_self _, ?_, ?_, ?_⟩
    · exact sepReflect (sepMap good v (fun i => mem i.rev)) (e (Fin.rev 0))
        (fun i => Nat.add_sub_of_le (hi i.rev))
    · intro i j hij
      have := e.strictMono (Fin.rev_lt_rev.mpr hij)
      have := hi i.rev
      change e (Fin.rev 0) - e i.rev < e (Fin.rev 0) - e j.rev
      omega
    · simpa only [Fin.rev_rev] using span
    · simp only [Fin.rev_rev]
      have := lo (Fin.rev 1)
      have := lo 1
      have := hi (Fin.rev 1)
      have := hi 1
      omega

/- An eight-point example. The key is the mean scaled by lcm(1,...,8).
Only injectivity on nonempty subsets of this set is needed. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
theorem exampleEight : hasDistinctMeans {1,2,8,31,77,143,154,169} := by
  let s : Finset ℕ := {1,2,8,31,77,143,154,169}
  let ps := s.powerset.filter fun t => t.Nonempty
  let key (u : Finset ℕ) := (840 * ∑ x ∈ u, x) / u.card
  have count : (ps.image key).card = ps.card := by
    unfold key ps s
    decide +kernel
  intro u v hu hv hun hvn h
  apply (card_image_iff.mp count) (show u ∈ ps from
    mem_filter.mpr ⟨mem_powerset.mpr hu, hun⟩) (show v ∈ ps from
    mem_filter.mpr ⟨mem_powerset.mpr hv, hvn⟩)
  dsimp only [key]
  rw [← Nat.mul_div_mul_right _ _ (card_pos.mpr hvn),
      ← Nat.mul_div_mul_right (840 * ∑ x ∈ v, x) v.card (card_pos.mpr hun),
      mul_assoc, mul_assoc, h, Nat.mul_comm u.card v.card]

theorem excludeEight (h₂ : H2) (h₃ : H3) (h₄ : H4)
    (x : Fin 8 → ℕ) (sep : (∀ u v : Finset (Fin 8), u.Nonempty → v.Nonempty →
      (∑ i ∈ u, x i) * v.card = (∑ i ∈ v, x i) * u.card → u = v))
    (hz : x 0 = 0) (inc : StrictMono x) (diam : x 7 ≤ 126)
    (outer : x 1 + x 6 ≤ x 7) : False := by
  have six : (∀ u v : Finset (Fin 8), u.Nonempty → v.Nonempty → (u ∪ v).card ≤ 6 →
      (∑ i ∈ u, x i) * v.card = (∑ i ∈ v, x i) * u.card → u = v) := fun u v hu hv _ => sep u v hu hv
  have le := h₂ x inc hz diam outer six
  by_cases gap : x 1 ≤ 3
  · rcases h₃ x inc hz diam outer gap six with rfl | rfl
    · exact (show ({0,1,2,3,4,5} : Finset (Fin 8)) ≠ {0,2,7} by decide)
        (sep {0,1,2,3,4,5} {0,2,7} (by decide) (by decide) (by decide +kernel))
    · exact (show ({0,1,2,3,5,6} : Finset (Fin 8)) ≠ {1,4,5} by decide)
        (sep {0,1,2,3,5,6} {1,4,5} (by decide) (by decide) (by decide +kernel))
  · rcases h₄ x inc hz diam outer (by omega) le six with rfl | rfl | rfl
    · exact (show ({0,1,2,3,4,6} : Finset (Fin 8)) ≠ {1,2,5} by decide)
        (sep {0,1,2,3,4,6} {1,2,5} (by decide) (by decide) (by decide +kernel))
    · exact (show ({0,1,2,3,5,6} : Finset (Fin 8)) ≠ {0,2,7} by decide)
        (sep {0,1,2,3,5,6} {0,2,7} (by decide) (by decide) (by decide +kernel))
    · exact (show ({0,1,2,3,4,6} : Finset (Fin 8)) ≠ {0,7} by decide)
        (sep {0,1,2,3,4,6} {0,7} (by decide) (by decide) (by decide +kernel))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h₁ h₂ h₃ h₄ k lo hi
  rcases (show k = 7 ∨ k = 8 by omega) with rfl | rfl
  · change 64 ≤ a 7
    change a 7 = 75 at h₁
    omega
  · change 128 ≤ a 8
    apply le_csInf
    · exact ⟨169, {1,2,8,31,77,143,154,169}, by decide, by decide, exampleEight⟩
    · intro m hm
      obtain ⟨s,hc,hb,good⟩ := hm
      by_contra! lt
      have bound : ∀ i ∈ s, 0 < i ∧ i ≤ 126+1 := by
        intro i hi
        have := hb i hi
        omega
      obtain ⟨x,hx,hz,inc,diam,outer⟩ := normalized hc good bound
      exact excludeEight h₂ h₃ h₄ x hx hz inc diam outer

end OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R1
