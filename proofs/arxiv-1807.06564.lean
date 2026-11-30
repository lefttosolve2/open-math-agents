import OMAStatements.S_arxiv_1807_06564
import Mathlib

open OMA.S_arxiv_1807_06564

namespace OMA.P_arxiv_1807_06564

open Finset



variable {α : Type*} [DecidableEq α]

noncomputable def F (w : ℕ → ℝ) (s : Finset α) : ℝ :=
  ∑ P : Finpartition s, ∏ B ∈ P.parts, w B.card

lemma fiber (w : ℕ → ℝ) (s B : Finset α) (a : α) (haB : a ∈ B) (hBs : B ⊆ s) :
    ∑ P ∈ (univ : Finset (Finpartition s)).filter (fun P => P.part a = B),
        ∏ C ∈ P.parts, w C.card
      = w B.card * F w (s \ B) := by
  have hB : B ≠ ⊥ := Finset.ne_empty_of_mem haB
  have hdis : Disjoint (s \ B) B := disjoint_sdiff_self_left
  have hsup : (s \ B) ⊔ B = s := sdiff_union_of_subset hBs
  have hBQ : ∀ Q : Finpartition (s \ B), B ∉ Q.parts := by
    intro Q hQ
    have h1 := Q.le hQ
    have h2 : a ∈ s \ B := h1 haB
    simp [haB] at h2
  unfold F
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (fun Q => Q.extend hB hdis hsup) (fun P => P.avoid B) ?_ ?_ ?_ ?_ ?_
  · intro Q _
    simp only [mem_filter, mem_univ, true_and]
    exact (Q.extend hB hdis hsup).part_eq_of_mem (by rw [Finpartition.extend_parts]; exact mem_insert_self _ _) haB
  · intro P _
    exact mem_univ _
  · intro Q _
    ext c
    simp only [Finpartition.mem_avoid, Finpartition.extend_parts, mem_insert]
    constructor
    · rintro ⟨d, hd | hd, hdB, rfl⟩
      · exact absurd (hd ▸ le_refl B) hdB
      · have hdisj : Disjoint d B := hdis.mono_left (Q.le hd)
        rw [hdisj.sdiff_eq_left]
        exact hd
    · intro hc
      have hdisj : Disjoint c B := hdis.mono_left (Q.le hc)
      refine ⟨c, Or.inr hc, ?_, hdisj.sdiff_eq_left⟩
      intro hcB
      have hne := Q.ne_bot hc
      exact hne (hdisj.eq_bot_of_le hcB)
  · intro P hP
    simp only [mem_filter, mem_univ, true_and] at hP
    have haS : a ∈ s := hBs haB
    have hBmem : B ∈ P.parts := by
      rw [← hP]; exact (P.part_mem).2 haS
    ext c
    simp only [Finpartition.extend_parts, mem_insert, Finpartition.mem_avoid]
    constructor
    · rintro (rfl | ⟨d, hd, hdB, rfl⟩)
      · exact hBmem
      · have hne : d ≠ B := by rintro rfl; exact hdB le_rfl
        have hdisj : Disjoint d B := P.disjoint hd hBmem hne
        rw [hdisj.sdiff_eq_left]; exact hd
    · intro hc
      by_cases hcB : c = B
      · exact Or.inl hcB
      · right
        have hdisj : Disjoint c B := P.disjoint hc hBmem hcB
        refine ⟨c, hc, ?_, hdisj.sdiff_eq_left⟩
        intro hle
        exact P.ne_bot hc (hdisj.eq_bot_of_le hle)
  · intro Q _
    simp only [Finpartition.extend_parts]
    rw [prod_insert (hBQ Q)]

lemma decomp (w : ℕ → ℝ) (s : Finset α) (a : α) (ha : a ∈ s) :
    F w s = ∑ t ∈ (s.erase a).powerset, w (t.card + 1) * F w (s \ insert a t) := by
  have hmap : ∀ P ∈ (univ : Finset (Finpartition s)),
      (P.part a).erase a ∈ (s.erase a).powerset := by
    intro P _
    rw [mem_powerset]
    exact erase_subset_erase a (P.part_subset a)
  unfold F
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl ?_
  intro t ht
  rw [mem_powerset] at ht
  have hat : a ∉ t := fun h => by simpa using ht h
  have hfilt : (univ : Finset (Finpartition s)).filter (fun P => (P.part a).erase a = t)
      = (univ : Finset (Finpartition s)).filter (fun P => P.part a = insert a t) := by
    ext P
    simp only [mem_filter, mem_univ, true_and]
    have hmem : a ∈ P.part a := (P.mem_part_self).2 ha
    constructor
    · intro h; rw [← h, insert_erase hmem]
    · intro h; rw [h, erase_insert hat]
  rw [hfilt]
  have := fiber w s (insert a t) a (mem_insert_self a t)
    (insert_subset ha (ht.trans (erase_subset a s)))
  rw [this, card_insert_of_notMem hat]
  rfl

lemma F_empty (w : ℕ → ℝ) : F w (∅ : Finset α) = 1 := by
  unfold F
  have : ∀ P : Finpartition (∅ : Finset α), P.parts = ∅ := fun P =>
    Finpartition.parts_eq_empty_iff.2 rfl
  have hu : (univ : Finset (Finpartition (∅ : Finset α))) = {⊥} := by
    ext P
    simp only [mem_univ, mem_singleton, true_iff]
    ext c
    rw [this P, this ⊥]
  rw [hu, sum_singleton, this ⊥, prod_empty]

lemma F_eq (w : ℕ → ℝ) (h : ℕ → ℝ) (h0 : h 0 = 1)
    (hrec : ∀ n, h (n + 1) = ∑ j ∈ range (n + 1), (n.choose j : ℝ) * (w (j + 1) * h (n - j))) :
    ∀ s : Finset α, F w s = h s.card := by
  intro s
  induction hs : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp at hs; subst hs; rw [F_empty, h0]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := card_pos.2 ⟨a, ha⟩; omega⟩
      rw [decomp w s a ha]
      have hcard : (s.erase a).card = m := by rw [card_erase_of_mem ha]; omega
      have step : ∀ t ∈ (s.erase a).powerset,
          w (t.card + 1) * F w (s \ insert a t) = w (t.card + 1) * h (m - t.card) := by
        intro t ht
        rw [mem_powerset] at ht
        have hat : a ∉ t := fun h => by simpa using ht h
        have hsub : insert a t ⊆ s := insert_subset ha (ht.trans (erase_subset a s))
        have htc : t.card ≤ m := hcard ▸ card_le_card ht
        have hc : (s \ insert a t).card = m - t.card := by
          rw [card_sdiff_of_subset hsub, card_insert_of_notMem hat]; omega
        rw [ih (m - t.card) (by omega) _ hc]
      rw [sum_congr rfl step, sum_powerset_apply_card (fun k => w (k + 1) * h (m - k)), hcard,
        hrec m]
      simp [nsmul_eq_mul]


noncomputable def P (c : ℝ) (m : ℕ) : ℝ := ∏ j ∈ range m, (c + j)

lemma P_succ' (c : ℝ) (m : ℕ) : P c (m + 1) = c * P (c + 1) m := by
  unfold P
  rw [prod_range_succ', mul_comm]
  congr 1
  · simp
  · refine prod_congr rfl fun j _ => ?_
    push_cast; ring

lemma hockey (c : ℝ) (m : ℕ) :
    ∑ i ∈ range (m + 1), P c i / (i.factorial : ℝ) = P (c + 1) m / (m.factorial : ℝ) := by
  induction m with
  | zero => simp [P]
  | succ m ih =>
    rw [sum_range_succ, ih, P_succ']
    have h1 : P (c + 1) (m + 1) = P (c + 1) m * (c + 1 + m) := by
      unfold P; rw [prod_range_succ]
    rw [h1, Nat.factorial_succ]
    have hm : (m.factorial : ℝ) ≠ 0 := by positivity
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

noncomputable def w (θ : ℝ) (m : ℕ) : ℝ := if Even m then θ * Real.Gamma m else 0

noncomputable def h (θ : ℝ) (n : ℕ) : ℝ :=
  if Even n then (n.factorial : ℝ) / ((n / 2).factorial : ℝ) * P (θ / 2) (n / 2) else 0

lemma sum_range_two_mul (f : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ range (2 * k), f j = ∑ i ∈ range k, (f (2 * i) + f (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

lemma hrec (θ : ℝ) : ∀ n, h θ (n + 1) =
    ∑ j ∈ range (n + 1), (n.choose j : ℝ) * (w θ (j + 1) * h θ (n - j)) := by
  intro n
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hne : ¬ Even (m + m + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨m, by ring⟩
    rw [h, if_neg hne]; symm
    apply sum_eq_zero
    intro j hj
    rw [mem_range] at hj
    unfold w h
    by_cases hj1 : Even (j + 1)
    · have : ¬ Even (m + m - j) := by
        obtain ⟨r, hr⟩ := hj1
        rw [Nat.not_even_iff_odd]; exact ⟨m - r, by omega⟩
      rw [if_neg this]; ring
    · rw [if_neg hj1]; ring
  · have he : Even (2 * m + 1 + 1) := ⟨m + 1, by ring⟩
    have hd : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [h, if_pos he, hd, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, sum_range_two_mul]
    have term : ∀ i ∈ range (m + 1),
        ((2 * m + 1).choose (2 * i) : ℝ) * (w θ (2 * i + 1) * h θ (2 * m + 1 - 2 * i)) +
        ((2 * m + 1).choose (2 * i + 1) : ℝ) *
          (w θ (2 * i + 1 + 1) * h θ (2 * m + 1 - (2 * i + 1)))
        = θ * ((2 * m + 1).factorial : ℝ) * (P (θ / 2) (m - i) / ((m - i).factorial : ℝ)) := by
      intro i hi
      rw [mem_range] at hi
      have hw0 : w θ (2 * i + 1) = 0 := by
        unfold w; rw [if_neg]; rw [Nat.not_even_iff_odd]; exact ⟨i, rfl⟩
      have hw1 : w θ (2 * i + 1 + 1) = θ * ((2 * i + 1).factorial : ℝ) := by
        unfold w; rw [if_pos ⟨i + 1, by ring⟩, ← Real.Gamma_nat_eq_factorial]; push_cast; ring_nf
      have hsub : 2 * m + 1 - (2 * i + 1) = 2 * (m - i) := by omega
      have hh : h θ (2 * (m - i)) =
          ((2 * (m - i)).factorial : ℝ) / ((m - i).factorial : ℝ) * P (θ / 2) (m - i) := by
        unfold h; rw [if_pos ⟨m - i, by ring⟩, show 2 * (m - i) / 2 = m - i by omega]
      have hch : ((2 * m + 1).choose (2 * i + 1) : ℝ) * ((2 * i + 1).factorial : ℝ) *
          ((2 * (m - i)).factorial : ℝ) = ((2 * m + 1).factorial : ℝ) := by
        have := Nat.choose_mul_factorial_mul_factorial (show 2 * i + 1 ≤ 2 * m + 1 by omega)
        rw [show 2 * m + 1 - (2 * i + 1) = 2 * (m - i) by omega] at this
        exact_mod_cast this
      rw [hw0, hw1, hsub, hh, ← hch]
      have hf : ((m - i).factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [sum_congr rfl term, ← mul_sum]
    have hrefl : ∑ i ∈ range (m + 1), P (θ / 2) (m - i) / ((m - i).factorial : ℝ) =
        ∑ i ∈ range (m + 1), P (θ / 2) i / (i.factorial : ℝ) := by
      have := sum_range_reflect (fun i => P (θ / 2) i / (i.factorial : ℝ)) (m + 1)
      simpa using this
    rw [hrefl, hockey, P_succ', show 2 * (m + 1) = (2 * m + 1) + 1 by ring,
      Nat.factorial_succ (2 * m + 1), Nat.factorial_succ m]
    have hm : (m.factorial : ℝ) ≠ 0 := by positivity
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

lemma Gamma_add_nat (c : ℝ) (hc : 0 < c) (m : ℕ) :
    Real.Gamma (c + m) = Real.Gamma c * P c m := by
  induction m with
  | zero => simp [P]
  | succ m ih =>
    unfold P at *
    rw [prod_range_succ, ← mul_assoc, ← ih]
    push_cast
    rw [← add_assoc, Real.Gamma_add_one (by positivity)]
    ring


end OMA.P_arxiv_1807_06564

open Finset OMA.P_arxiv_1807_06564 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_06564.main := by
  intro θ hθ k
  have hM : ∀ X : Finpartition (univ : Finset (Fin (2 * k))),
      M θ X = Real.Gamma θ / Real.Gamma (θ + 2 * k) *
        ∏ B ∈ X.parts, (θ * Real.Gamma (B.card : ℝ)) := by
    intro X
    unfold M
    rw [prod_mul_distrib, prod_const]
    push_cast
    ring
  have hsum : Meven θ k = Real.Gamma θ / Real.Gamma (θ + 2 * k) *
      F (w θ) (univ : Finset (Fin (2 * k))) := by
    unfold Meven F
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun X _ => ?_
    rw [hM X]
    unfold w
    rw [prod_ite_zero]
    split_ifs <;> simp
  rw [hsum, F_eq (w θ) (h θ) (by simp [h, P]) (hrec θ), card_univ, Fintype.card_fin]
  have hh : h θ (2 * k) = ((2 * k).factorial : ℝ) / (k.factorial : ℝ) * P (θ / 2) k := by
    unfold h; rw [if_pos ⟨k, by ring⟩, show 2 * k / 2 = k by omega]
  rw [hh]
  have h1 : Real.Gamma (2 * k + 1) = ((2 * k).factorial : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial]; push_cast; ring_nf
  have h2 : Real.Gamma (k + 1) = (k.factorial : ℝ) := Real.Gamma_nat_eq_factorial k
  have h3 : Real.Gamma (k + θ / 2) = Real.Gamma (θ / 2) * P (θ / 2) k := by
    rw [← Gamma_add_nat (θ / 2) (by positivity) k, add_comm]
  rw [h1, h2, h3, show θ + 2 * (k : ℝ) = 2 * k + θ by ring]
  have g1 : Real.Gamma (θ / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have g2 : Real.Gamma (2 * k + θ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have g3 : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp
