import OMAReductions.R_Erdos94_erdos_94_variants_regular_ngon_R2
import Mathlib

/-! Squared distance multiplicities of the regular n-gon, even case.
Vertices `k`, `l` are at distance `2 sin (π d / n)` with `d = |k - l|`. This
value is symmetric under `d ↦ n - d` and injective for `2 d ≤ n`, so the
distance classes are indexed by `j ∈ [1, n / 2]`, and the class of `j` holds
`n` unordered pairs (or `n / 2` when `2 j = n`). The count of ordered index
pairs is done with indicator sums. -/

namespace Erdos94NGonR2H2

open Finset

lemma cnt (n d : ℕ) :
    ∑ k ∈ range n, ∑ l ∈ range n, (if k + d = l then 1 else 0) = n - d := by
  simp only [Finset.sum_ite_eq, mem_range]
  rw [← Finset.card_filter]
  have : (range n).filter (fun k => k + d < n) = range (n - d) := by
    ext k; simp only [mem_filter, mem_range]; omega
  rw [this, card_range]

lemma cnt' (n d : ℕ) :
    ∑ k ∈ range n, ∑ l ∈ range n, (if l + d = k then 1 else 0) = n - d := by
  rw [Finset.sum_comm]; exact cnt n d

theorem core {X : Type*} [MetricSpace X] [DecidableEq X] (n : ℕ) (hn : 0 < n) (p : ℕ → X) (g : ℕ → ℝ)
    (hd : ∀ k < n, ∀ l < n, dist (p k) (p l) = g (k - l + (l - k)))
    (hsymm : ∀ d ≤ n, g (n - d) = g d)
    (hinj : ∀ a b, 2 * a ≤ n → 2 * b ≤ n → g a = g b → a = b) :
    ∑ u ∈ distanceSet ((range n).image p),
      (distanceMultiplicity ((range n).image p) u : ℝ) ^ 2 =
      ∑ j ∈ Icc 1 (n / 2), (((if 2 * j = n then n / 2 else n : ℕ) : ℝ)) ^ 2 := by
  classical
  have key : ∀ d j, 1 ≤ d → d < n → 1 ≤ j → 2 * j ≤ n →
      (g d = g j ↔ d = j ∨ d = n - j) := by
    intro d j hd1 hdn hj1 hj2
    constructor
    · intro h
      by_cases h2 : 2 * d ≤ n
      · exact Or.inl (hinj d j h2 hj2 h)
      · right
        have := hinj (n - d) j (by omega) hj2 (by rw [hsymm d hdn.le]; exact h)
        omega
    · rintro (rfl | rfl)
      · rfl
      · exact hsymm j (by omega)
  have g0 : ∀ d, d < n → g d = g 0 → d = 0 := by
    intro d hdn h
    by_contra hne
    by_cases h2 : 2 * d ≤ n
    · exact hne (hinj d 0 h2 (by omega) h)
    · have := hinj (n - d) 0 (by omega) (by omega) (by rw [hsymm d hdn.le]; exact h)
      omega
  have e0 : g 0 = 0 := by
    have := hd 0 hn 0 hn
    simpa using this.symm
  have pinj : ∀ k < n, ∀ l < n, p k = p l → k = l := by
    intro k hk l hl h
    have h0 : g (k - l + (l - k)) = g 0 := by
      rw [← hd k hk l hl, h, dist_self, e0]
    have := g0 _ (by omega) h0
    omega
  have cardimg : ∀ T : Finset (ℕ × ℕ), T ⊆ range n ×ˢ range n →
      (T.image (Prod.map p p)).card = T.card := by
    intro T hT
    apply card_image_of_injOn
    rintro ⟨a, b⟩ ha ⟨c, d⟩ hc h
    have ha' := mem_product.mp (hT (mem_coe.mp ha))
    have hc' := mem_product.mp (hT (mem_coe.mp hc))
    simp only [Prod.map_apply, Prod.mk.injEq] at h
    simp only [mem_range] at ha' hc'
    exact Prod.ext (pinj a ha'.1 c hc'.1 h.1) (pinj b ha'.2 d hc'.2 h.2)
  have mult : ∀ j ∈ Icc 1 (n / 2), distanceMultiplicity ((range n).image p) (g j) =
      if 2 * j = n then n / 2 else n := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
    have hj2' : 2 * j ≤ n := by omega
    unfold distanceMultiplicity
    have e1 : ((range n).image p).offDiag.filter
        (fun pair : X × X => dist pair.1 pair.2 = g j) =
        ((range n ×ˢ range n).filter (fun kl : ℕ × ℕ => kl.1 + j = kl.2 ∨
          kl.1 + (n - j) = kl.2 ∨ kl.2 + j = kl.1 ∨ kl.2 + (n - j) = kl.1)).image
          (Prod.map p p) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_offDiag, mem_image, mem_product, mem_range, Prod.map_apply,
        Prod.mk.injEq, Prod.exists]
      constructor
      · rintro ⟨⟨⟨k, hk, rfl⟩, ⟨l, hl, rfl⟩, hne⟩, hdist⟩
        have hkl : k ≠ l := fun h => hne (h ▸ rfl)
        rw [hd k hk l hl, key _ j (by omega) (by omega) hj1 hj2'] at hdist
        exact ⟨k, l, ⟨⟨hk, hl⟩, by omega⟩, rfl, rfl⟩
      · rintro ⟨k, l, ⟨⟨hk, hl⟩, h⟩, rfl, rfl⟩
        have hkl : k ≠ l := by omega
        refine ⟨⟨⟨k, hk, rfl⟩, ⟨l, hl, rfl⟩, fun h' => hkl (pinj k hk l hl h')⟩, ?_⟩
        rw [hd k hk l hl, key _ j (by omega) (by omega) hj1 hj2']
        omega
    rw [e1, cardimg _ (filter_subset _ _), card_filter, sum_product]
    dsimp only
    by_cases h2 : 2 * j = n
    · have hite : ∀ k l : ℕ, (if k + j = l ∨ k + (n - j) = l ∨ l + j = k ∨ l + (n - j) = k
          then 1 else 0) = (if k + j = l then 1 else 0) + (if l + j = k then 1 else 0) := by
        intro k l; split_ifs <;> omega
      rw [if_pos h2]
      simp only [hite, sum_add_distrib, cnt, cnt']
      omega
    · have hite : ∀ k l : ℕ, (if k + j = l ∨ k + (n - j) = l ∨ l + j = k ∨ l + (n - j) = k
          then 1 else 0) = (if k + j = l then 1 else 0) + (if k + (n - j) = l then 1 else 0)
            + (if l + j = k then 1 else 0) + (if l + (n - j) = k then 1 else 0) := by
        intro k l; split_ifs <;> omega
      rw [if_neg h2]
      simp only [hite, sum_add_distrib, cnt, cnt']
      omega
  have ds : distanceSet ((range n).image p) = (Icc 1 (n / 2)).image g := by
    ext u
    simp only [distanceSet, mem_image, mem_offDiag, mem_range, mem_Icc, Prod.exists]
    constructor
    · rintro ⟨x, y, ⟨⟨k, hk, rfl⟩, ⟨l, hl, rfl⟩, hne⟩, rfl⟩
      have hkl : k ≠ l := fun h => hne (h ▸ rfl)
      rw [hd k hk l hl]
      by_cases h2 : 2 * (k - l + (l - k)) ≤ n
      · exact ⟨_, ⟨by omega, by omega⟩, rfl⟩
      · exact ⟨n - (k - l + (l - k)), ⟨by omega, by omega⟩, hsymm _ (by omega)⟩
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
      have hjn : j < n := by omega
      refine ⟨p 0, p j, ⟨⟨0, hn, rfl⟩, ⟨j, hjn, rfl⟩, fun h => ?_⟩, ?_⟩
      · have := pinj 0 hn j hjn h; omega
      · rw [hd 0 hn j hjn]; congr 1; omega
  rw [ds, sum_image (by
    intro a ha b hb h
    simp only [coe_Icc, Set.mem_Icc] at ha hb
    exact hinj a b (by omega) (by omega) h)]
  exact sum_congr rfl (fun j hj => by rw [mult j hj])

open Real in
lemma dist_aux (a b θ : ℝ) (h : a - b = 2 * θ ∨ a - b = -(2 * θ)) (hθ : 0 ≤ sin θ) :
    dist (!₂[cos a, sin a] : EuclideanSpace ℝ (Fin 2)) !₂[cos b, sin b] = 2 * sin θ := by
  have h1 : (cos a - cos b) ^ 2 + (sin a - sin b) ^ 2 = 2 - 2 * cos (a - b) := by
    rw [cos_sub]
    linear_combination (sin_sq_add_cos_sq a) + (sin_sq_add_cos_sq b)
  have h2 : cos (a - b) = cos (2 * θ) := by
    rcases h with h | h <;> rw [h]
    exact cos_neg _
  have h3 : (2 * sin θ) ^ 2 = 2 - 2 * cos (2 * θ) := by
    rw [cos_two_mul]
    linear_combination 4 * sin_sq_add_cos_sq θ
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h1, h2, ← h3, Real.sqrt_sq (by linarith)]

open Real in
lemma dist_ngon (n k l : ℕ) (hn : 0 < n) (hk : k < n) (hl : l < n) :
    dist (!₂[cos (2 * π * k / n), sin (2 * π * k / n)] : EuclideanSpace ℝ (Fin 2))
      !₂[cos (2 * π * l / n), sin (2 * π * l / n)] =
      2 * sin (π * ((k - l + (l - k) : ℕ) : ℝ) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply dist_aux
  · rcases le_total k l with h | h
    · right
      rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]; ring
    · left
      rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]; ring
  · apply sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · have : ((k - l + (l - k) : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : k - l + (l - k) ≤ n)
      rw [div_le_iff₀ hn']
      exact mul_le_mul_of_nonneg_left this pi_pos.le

open Real in
theorem ngon_sum (n : ℕ) (hn : 0 < n) :
    ∑ u ∈ distanceSet (Erdos94.regularNGon n),
      (distanceMultiplicity (Erdos94.regularNGon n) u : ℝ) ^ 2 =
      ∑ j ∈ Icc 1 (n / 2), (((if 2 * j = n then n / 2 else n : ℕ) : ℝ)) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsymm : ∀ d ≤ n, (fun d : ℕ => 2 * sin (π * (d : ℝ) / n)) (n - d) =
      (fun d : ℕ => 2 * sin (π * (d : ℝ) / n)) d := ?_
  have hinj : ∀ a b : ℕ, 2 * a ≤ n → 2 * b ≤ n →
      (fun d : ℕ => 2 * sin (π * (d : ℝ) / n)) a =
      (fun d : ℕ => 2 * sin (π * (d : ℝ) / n)) b → a = b := ?_
  · exact core n hn
      (fun k : ℕ => (!₂[cos (2 * π * k / n), sin (2 * π * k / n)] : EuclideanSpace ℝ (Fin 2)))
      (fun d : ℕ => 2 * sin (π * (d : ℝ) / n))
      (fun k hk l hl => dist_ngon n k l hn hk hl) hsymm hinj
  · intro a b ha hb h
    have hb' : ∀ c : ℕ, 2 * c ≤ n → π * (c : ℝ) / n ∈ Set.Icc (-(π / 2)) (π / 2) := by
      intro c hc
      have hc' : (2 : ℝ) * c ≤ n := by exact_mod_cast hc
      constructor
      · have : 0 ≤ π * (c : ℝ) / n := by positivity
        linarith [pi_pos]
      · rw [div_le_iff₀ hn']
        nlinarith [pi_pos]
    have h' : sin (π * (a : ℝ) / n) = sin (π * (b : ℝ) / n) := by
      have h2 : 2 * sin (π * (a : ℝ) / n) = 2 * sin (π * (b : ℝ) / n) := h
      linarith
    have := injOn_sin (hb' a ha) (hb' b hb) h'
    field_simp at this
    exact_mod_cast this
  · intro d hd
    show 2 * sin (π * ((n - d : ℕ) : ℝ) / n) = 2 * sin (π * (d : ℝ) / n)
    rw [Nat.cast_sub hd, ← sin_pi_sub]
    congr 2
    field_simp
    ring

end Erdos94NGonR2H2

open Erdos94NGonR2H2 Finset in
theorem OMA.solution : OMA.R_Erdos94_erdos_94_variants_regular_ngon_R2.H2 := by
  intro n heven
  obtain ⟨t, rfl⟩ := heven
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [Erdos94.regularNGon, distanceSet]
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [ngon_sum _ (by omega)]
  have hdiv : (s + 1 + (s + 1)) / 2 = s + 1 := by omega
  rw [hdiv, sum_Icc_succ_top (by omega)]
  have : ∀ j ∈ Icc 1 s,
      (((if 2 * j = s + 1 + (s + 1) then s + 1 else s + 1 + (s + 1) : ℕ) : ℝ)) ^ 2 =
        ((s + 1 + (s + 1) : ℕ) : ℝ) ^ 2 := by
    intro j hj
    have := (mem_Icc.mp hj).2
    rw [if_neg (by omega)]
  rw [sum_congr rfl this, sum_const, Nat.card_Icc, if_pos (by omega)]
  have hs : s + 1 - 1 = s := by omega
  rw [hs]
  push_cast
  simp only [nsmul_eq_mul]
  ring
