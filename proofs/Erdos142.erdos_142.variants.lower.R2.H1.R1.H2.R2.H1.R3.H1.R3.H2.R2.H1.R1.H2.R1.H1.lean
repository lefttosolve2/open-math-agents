import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R3.H2.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R3.H2.R2.H1.R1.H2.R1
-- Credit: @joffewilliam
-- Delete unrooted elements one at a time. Each deletion destroys at most 3t progressions among the
-- deleted elements, while a large set contains many progressions by averaging over subsets.

open Finset

namespace OMA.ScoutRooted

/-- Every element of U lies on a progression in U that avoids any small set missing the element. -/
def Good (t : ℕ) (U : Finset ℕ) : Prop :=
  ∀ x ∈ U, ∀ F : Finset ℕ, x ∉ F → F.card ≤ t → ∃ a d : ℕ, 0 < d ∧ a ∈ U \ F ∧ a + d ∈ U \ F
    ∧ a + 2 * d ∈ U \ F ∧ (a = x ∨ a + d = x ∨ a + 2 * d = x)

/-- Progressions of D, as pairs of first term and difference. -/
def Q (N : ℕ) (D : Finset ℕ) : Finset (ℕ × ℕ) :=
  (D ×ˢ range N).filter (fun p => 0 < p.2 ∧ p.1 + p.2 ∈ D ∧ p.1 + 2 * p.2 ∈ D)

lemma peel (N t : ℕ) (V : Finset ℕ) : V ⊆ range N →
    ∃ U ⊆ V, Good t U ∧ (Q N (V \ U)).card ≤ 3 * t * (V \ U).card := by
  induction V using Finset.strongInduction with
  | H V ih =>
    intro hV
    by_cases hg : Good t V
    · refine ⟨V, Finset.Subset.refl _, hg, ?_⟩
      rw [Finset.sdiff_self]
      simp [Q]
    unfold Good at hg
    simp only [not_forall] at hg
    obtain ⟨x, hx, F, hxF, hF, hno⟩ := hg
    obtain ⟨U, hU, hUg, hQ⟩ := ih (V.erase x) (Finset.erase_ssubset hx)
      ((Finset.erase_subset _ _).trans hV)
    refine ⟨U, hU.trans (Finset.erase_subset _ _), hUg, ?_⟩
    have hxU : x ∉ U := fun h => (Finset.mem_erase.1 (hU h)).1 rfl
    have e : V \ U = insert x (V.erase x \ U) := by
      ext y
      by_cases h : y = x
      · subst h
        simp [hx, hxU]
      · simp [h]
    have hcard : (V \ U).card = (V.erase x \ U).card + 1 := by
      rw [e, Finset.card_insert_of_notMem]
      simp
    have hsub : Q N (V \ U) ⊆ Q N (V.erase x \ U) ∪ F.biUnion (fun f =>
        ({(min x f, max x f - min x f), (min x f, (max x f - min x f) / 2),
          (min x f - (max x f - min x f), max x f - min x f)} : Finset (ℕ × ℕ))) := by
      intro p hp
      obtain ⟨hp1, hd, hm, hl⟩ := Finset.mem_filter.1 hp
      obtain ⟨hf, hr⟩ := Finset.mem_product.1 hp1
      by_cases hin : p.1 = x ∨ p.1 + p.2 = x ∨ p.1 + 2 * p.2 = x
      · refine Finset.mem_union_right _ ?_
        have hit : p.1 ∈ F ∨ p.1 + p.2 ∈ F ∨ p.1 + 2 * p.2 ∈ F := by
          by_contra hc
          simp only [not_or] at hc
          apply hno
          exact ⟨p.1, p.2, hd, Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hf).1, hc.1⟩,
            Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hm).1, hc.2.1⟩,
            Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hl).1, hc.2.2⟩, hin⟩
        obtain ⟨y, hyF, hy⟩ : ∃ y ∈ F, p.1 = y ∨ p.1 + p.2 = y ∨ p.1 + 2 * p.2 = y := by
          rcases hit with h | h | h
          · exact ⟨_, h, Or.inl rfl⟩
          · exact ⟨_, h, Or.inr (Or.inl rfl)⟩
          · exact ⟨_, h, Or.inr (Or.inr rfl)⟩
        have hxy : x ≠ y := fun h => hxF (by rw [h]; exact hyF)
        refine Finset.mem_biUnion.2 ⟨y, hyF, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
        omega
      · refine Finset.mem_union_left _ ?_
        simp only [not_or] at hin
        have keep : ∀ z, z ∈ V \ U → z ≠ x → z ∈ V.erase x \ U := fun z hz hne => by
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hz
          exact Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hne, h1⟩, h2⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨keep _ hf hin.1, hr⟩, hd,
          keep _ hm hin.2.1, keep _ hl hin.2.2⟩
    have h3 : (F.biUnion (fun f =>
        ({(min x f, max x f - min x f), (min x f, (max x f - min x f) / 2),
          (min x f - (max x f - min x f), max x f - min x f)} : Finset (ℕ × ℕ)))).card
        ≤ t * 3 := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_card_nsmul F _ 3 fun f _ => Finset.card_le_three).trans ?_
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ hF
    have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [hcard, Nat.mul_add, Nat.mul_one]
    omega

lemma avg (N R : ℕ) (D : Finset ℕ) (hD : D ⊆ range N) (hr2 : 2 ≤ R)
    (hR : rothNumberNat N ≤ R) (hbig : 2 * R < D.card) :
    D.card ^ 3 ≤ 8 * R ^ 2 * (Q N D).card := by
  have hfree : ∀ X ⊆ D, (∀ x d, 0 < d → x ∈ X → x + d ∈ X → x + 2 * d ∈ X → False) →
      X.card ≤ R := by
    intro X hX h
    have h3 : ThreeAPFree (X : Set ℕ) := by
      intro a ha b hb c hc e
      have ha' : a ∈ X := ha
      have hb' : b ∈ X := hb
      have hc' : c ∈ X := hc
      rcases lt_trichotomy a b with k | k | k
      · exfalso
        have e1 : a + (b - a) = b := by omega
        have e2 : a + 2 * (b - a) = c := by omega
        exact h a (b - a) (by omega) ha' (by rw [e1]; exact hb') (by rw [e2]; exact hc')
      · exact k
      · exfalso
        have e1 : c + (b - c) = b := by omega
        have e2 : c + 2 * (b - c) = a := by omega
        exact h c (b - c) (by omega) hc' (by rw [e1]; exact hb') (by rw [e2]; exact ha')
    exact (ThreeAPFree.le_rothNumberNat X h3 (fun x hx => Finset.mem_range.1 (hD (hX hx)))
      rfl).trans hR
  obtain ⟨m, hm⟩ : ∃ m, D.card = m + 3 := ⟨D.card - 3, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, 2 * R = j + 3 := ⟨2 * R - 3, by omega⟩
  have hjm : j ≤ m := by omega
  have hsubset : ∀ X ∈ D.powersetCard (j + 3), j + 3 ≤ R
      + ((Q N D).filter (fun p => p.1 ∈ X ∧ p.1 + p.2 ∈ X ∧ p.1 + 2 * p.2 ∈ X)).card := by
    intro X hX
    obtain ⟨hXD, hXc⟩ := Finset.mem_powersetCard.1 hX
    set F := (Q N D).filter (fun p => p.1 ∈ X ∧ p.1 + p.2 ∈ X ∧ p.1 + 2 * p.2 ∈ X) with hF
    have hf : (X \ F.image Prod.fst).card ≤ R := by
      refine hfree _ (fun z hz => hXD (Finset.mem_sdiff.1 hz).1) ?_
      intro x d hd h1 h2 h3
      obtain ⟨x1, x2⟩ := Finset.mem_sdiff.1 h1
      have y1 := (Finset.mem_sdiff.1 h2).1
      have z1 := (Finset.mem_sdiff.1 h3).1
      apply x2
      have hbound := Finset.mem_range.1 (hD (hXD z1))
      refine Finset.mem_image.2 ⟨(x, d), Finset.mem_filter.2 ⟨?_, x1, y1, z1⟩, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hXD x1, Finset.mem_range.2 (by omega)⟩,
        hd, hXD y1, hXD z1⟩
    have h1 : X.card ≤ (X \ F.image Prod.fst).card + (F.image Prod.fst).card :=
      Finset.card_le_card_sdiff_add_card
    have h2 : (F.image Prod.fst).card ≤ F.card := Finset.card_image_le
    omega
  have hcontain : ∀ p ∈ Q N D, ((D.powersetCard (j + 3)).filter
      (fun X => p.1 ∈ X ∧ p.1 + p.2 ∈ X ∧ p.1 + 2 * p.2 ∈ X)).card ≤ m.choose j := by
    intro p hp
    obtain ⟨hp1, hpos, hmid, hlast⟩ := Finset.mem_filter.1 hp
    have hfirst := (Finset.mem_product.1 hp1).1
    obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = {p.1, p.1 + p.2, p.1 + 2 * p.2} := ⟨_, rfl⟩
    have hS3 : S.card = 3 :=
      Finset.card_eq_three.2 ⟨p.1, p.1 + p.2, p.1 + 2 * p.2, by omega, by omega, by omega, hS⟩
    have hSD : S ⊆ D := by
      intro z hz
      simp only [hS, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h
      · rw [h]
        exact hfirst
      · rw [h]
        exact hmid
      · rw [h]
        exact hlast
    have hSX : ∀ X ∈ (D.powersetCard (j + 3)).filter
        (fun X => p.1 ∈ X ∧ p.1 + p.2 ∈ X ∧ p.1 + 2 * p.2 ∈ X), S ⊆ X := by
      intro X hX z hz
      obtain ⟨_, a, b, c⟩ := Finset.mem_filter.1 hX
      simp only [hS, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h
      · rw [h]
        exact a
      · rw [h]
        exact b
      · rw [h]
        exact c
    have hcard : (D \ S).card = m := by
      rw [Finset.card_sdiff_of_subset hSD, hS3, hm]
      omega
    have hinj : ((D.powersetCard (j + 3)).filter
        (fun X => p.1 ∈ X ∧ p.1 + p.2 ∈ X ∧ p.1 + 2 * p.2 ∈ X)).card
        ≤ ((D \ S).powersetCard j).card := by
      refine Finset.card_le_card_of_injOn (fun X => X \ S) (fun X hX => ?_) ?_
      · have hX' := Finset.mem_filter.1 hX
        obtain ⟨hXD, hXc⟩ := Finset.mem_powersetCard.1 hX'.1
        refine Finset.mem_powersetCard.2
          ⟨Finset.sdiff_subset_sdiff hXD (Finset.Subset.refl _), ?_⟩
        rw [Finset.card_sdiff_of_subset (hSX X hX), hS3, hXc]
        omega
      · intro X hX Y hY h
        have e1 := Finset.sdiff_union_of_subset (hSX X hX)
        have e2 := Finset.sdiff_union_of_subset (hSX Y hY)
        have h' : X \ S = Y \ S := h
        rw [← e1, ← e2, h']
    rwa [Finset.card_powersetCard, hcard] at hinj
  have hmain : (m + 3).choose (j + 3) * (j + 3)
      ≤ (m + 3).choose (j + 3) * R + (Q N D).card * m.choose j := by
    have h1 : ∑ _X ∈ D.powersetCard (j + 3), (j + 3)
        ≤ ∑ X ∈ D.powersetCard (j + 3), (R
          + ((Q N D).filter (fun p => p.1 ∈ X ∧ p.1 + p.2 ∈ X ∧ p.1 + 2 * p.2 ∈ X)).card) :=
      Finset.sum_le_sum hsubset
    have h2 : ∑ X ∈ D.powersetCard (j + 3),
          ((Q N D).filter (fun p => p.1 ∈ X ∧ p.1 + p.2 ∈ X ∧ p.1 + 2 * p.2 ∈ X)).card
        = ∑ p ∈ Q N D, ((D.powersetCard (j + 3)).filter
          (fun X => p.1 ∈ X ∧ p.1 + p.2 ∈ X ∧ p.1 + 2 * p.2 ∈ X)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have h3 := Finset.sum_le_sum hcontain
    rw [Finset.sum_const, smul_eq_mul] at h3
    rw [Finset.sum_const, Finset.sum_add_distrib, h2, Finset.sum_const, smul_eq_mul,
      smul_eq_mul, Finset.card_powersetCard, hm] at h1
    omega
  have hred : (m + 3).choose (j + 3) * R ≤ (Q N D).card * m.choose j := by
    have e : (m + 3).choose (j + 3) * (j + 3)
        = (m + 3).choose (j + 3) * R + (m + 3).choose (j + 3) * R := by
      rw [← hj]
      ring
    omega
  have hid : (m + 3) * (m + 2) * (m + 1) * m.choose j
      = (m + 3).choose (j + 3) * ((j + 3) * (j + 2) * (j + 1)) := by
    have a : (m + 1) * m.choose j = (m + 1).choose (j + 1) * (j + 1) :=
      Nat.add_one_mul_choose_eq m j
    have b : (m + 2) * (m + 1).choose (j + 1) = (m + 2).choose (j + 2) * (j + 2) :=
      Nat.add_one_mul_choose_eq (m + 1) (j + 1)
    have c : (m + 3) * (m + 2).choose (j + 2) = (m + 3).choose (j + 3) * (j + 3) :=
      Nat.add_one_mul_choose_eq (m + 2) (j + 2)
    calc (m + 3) * (m + 2) * (m + 1) * m.choose j
        = (m + 3) * (m + 2) * ((m + 1) * m.choose j) := by ring
      _ = (m + 3) * ((m + 2) * (m + 1).choose (j + 1)) * (j + 1) := by
          rw [a]
          ring
      _ = ((m + 3) * (m + 2).choose (j + 2)) * (j + 2) * (j + 1) := by
          rw [b]
          ring
      _ = (m + 3).choose (j + 3) * ((j + 3) * (j + 2) * (j + 1)) := by
          rw [c]
          ring
  have hCpos : 0 < (m + 3).choose (j + 3) := Nat.choose_pos (by omega)
  have hfall : R * ((m + 3) * (m + 2) * (m + 1))
      ≤ (Q N D).card * ((j + 3) * (j + 2) * (j + 1)) := by
    refine Nat.le_of_mul_le_mul_left ?_ hCpos
    calc (m + 3).choose (j + 3) * (R * ((m + 3) * (m + 2) * (m + 1)))
        = ((m + 3).choose (j + 3) * R) * ((m + 3) * (m + 2) * (m + 1)) := by ring
      _ ≤ ((Q N D).card * m.choose j) * ((m + 3) * (m + 2) * (m + 1)) :=
          Nat.mul_le_mul_right _ hred
      _ = (Q N D).card * ((m + 3) * (m + 2) * (m + 1) * m.choose j) := by ring
      _ = (m + 3).choose (j + 3) * ((Q N D).card * ((j + 3) * (j + 2) * (j + 1))) := by
          rw [hid]
          ring
  have hcube : (R : ℝ) * ((m : ℝ) + 3) ^ 3 ≤ ((Q N D).card : ℝ) * ((j : ℝ) + 3) ^ 3 := by
    have h : (R : ℝ) * (((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1))
        ≤ ((Q N D).card : ℝ) * (((j : ℝ) + 3) * ((j : ℝ) + 2) * ((j : ℝ) + 1)) := by
      exact_mod_cast hfall
    have hjm' : (j : ℝ) ≤ m := by exact_mod_cast hjm
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have p1 : ((j : ℝ) + 2) * ((m : ℝ) + 3) ≤ ((j : ℝ) + 3) * ((m : ℝ) + 2) := by nlinarith
    have p2 : ((j : ℝ) + 1) * ((m : ℝ) + 3) ≤ ((j : ℝ) + 3) * ((m : ℝ) + 1) := by nlinarith
    have p := mul_le_mul p1 p2 (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by linarith))
    have hpos : (0 : ℝ) < ((m : ℝ) + 2) * ((m : ℝ) + 1) :=
      mul_pos (by linarith) (by linarith)
    refine le_of_mul_le_mul_right ?_ hpos
    calc (R : ℝ) * ((m : ℝ) + 3) ^ 3 * (((m : ℝ) + 2) * ((m : ℝ) + 1))
        = ((R : ℝ) * (((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1)))
            * ((m : ℝ) + 3) ^ 2 := by ring
      _ ≤ (((Q N D).card : ℝ) * (((j : ℝ) + 3) * ((j : ℝ) + 2) * ((j : ℝ) + 1)))
            * ((m : ℝ) + 3) ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = ((Q N D).card : ℝ) * ((j : ℝ) + 3) * ((((j : ℝ) + 2) * ((m : ℝ) + 3))
            * (((j : ℝ) + 1) * ((m : ℝ) + 3))) := by ring
      _ ≤ ((Q N D).card : ℝ) * ((j : ℝ) + 3) * ((((j : ℝ) + 3) * ((m : ℝ) + 2))
            * (((j : ℝ) + 3) * ((m : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left p (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      _ = ((Q N D).card : ℝ) * ((j : ℝ) + 3) ^ 3 * (((m : ℝ) + 2) * ((m : ℝ) + 1)) := by ring
  have hfinal : (D.card : ℝ) ^ 3 ≤ 8 * (R : ℝ) ^ 2 * ((Q N D).card : ℝ) := by
    have eA : (D.card : ℝ) = (m : ℝ) + 3 := by exact_mod_cast hm
    have ej : (j : ℝ) + 3 = 2 * (R : ℝ) := by exact_mod_cast hj.symm
    have rpos : (0 : ℝ) < (R : ℝ) := by
      have : 0 < R := by omega
      exact_mod_cast this
    rw [ej] at hcube
    rw [eA]
    refine le_of_mul_le_mul_left ?_ rpos
    calc (R : ℝ) * ((m : ℝ) + 3) ^ 3
        ≤ ((Q N D).card : ℝ) * (2 * (R : ℝ)) ^ 3 := hcube
      _ = (R : ℝ) * (8 * (R : ℝ) ^ 2 * ((Q N D).card : ℝ)) := by ring
  exact_mod_cast hfinal

end OMA.ScoutRooted

open OMA.ScoutRooted in
theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1_H2_R1.H1 := by
  intro N R A hA hR h2 t
  obtain ⟨U, hUA, hUg, hQ⟩ := peel N t A hA
  refine ⟨U, hUA, ?_, hUg⟩
  have hcard := Finset.card_sdiff_add_card_eq_card hUA
  suffices h : (A \ U).card ≤ Nat.sqrt (32 * R ^ 2 * (1 + 3 * t)) by omega
  rw [Nat.le_sqrt]
  by_cases hsmall : (A \ U).card ≤ 2 * R
  · calc (A \ U).card * (A \ U).card ≤ (2 * R) * (2 * R) := Nat.mul_le_mul hsmall hsmall
      _ = 4 * R ^ 2 * 1 := by ring
      _ ≤ 32 * R ^ 2 * (1 + 3 * t) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (by omega)
  · have h := avg N R (A \ U) (Finset.sdiff_subset.trans hA) h2 hR (not_le.1 hsmall)
    have hpos : 0 < (A \ U).card := by omega
    have h3 : (A \ U).card * (A \ U).card ≤ 24 * R ^ 2 * t := by
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc (A \ U).card * (A \ U).card * (A \ U).card = (A \ U).card ^ 3 := by ring
        _ ≤ 8 * R ^ 2 * (Q N (A \ U)).card := h
        _ ≤ 8 * R ^ 2 * (3 * t * (A \ U).card) := Nat.mul_le_mul_left _ hQ
        _ = 24 * R ^ 2 * t * (A \ U).card := by ring
    refine h3.trans ?_
    have e1 : 24 * R ^ 2 * t = R ^ 2 * (24 * t) := by ring
    have e2 : 32 * R ^ 2 * (1 + 3 * t) = R ^ 2 * (32 + 96 * t) := by ring
    rw [e1, e2]
    exact Nat.mul_le_mul_left _ (by omega)
