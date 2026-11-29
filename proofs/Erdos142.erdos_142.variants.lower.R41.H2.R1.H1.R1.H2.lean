import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R1

import Mathlib.Tactic

theorem m1_no_pos_ap {S : Finset ℕ} {k : ℕ} (hk : 1 < k)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  rintro ⟨a, d, hd, ha⟩
  let f : ℕ → ℕ := fun i => a + i * d
  let U := (Finset.range k).image f
  have hinj : Function.Injective f := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hcard : ENat.card (U : Set ℕ) = (k : ℕ∞) := by
    simp [U, Finset.card_image_of_injective _ hinj]
  have hsub : (U : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact ha i (Finset.mem_range.mp hi)
  have hterms : (U : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨i, ?_, ?_⟩
      · exact_mod_cast Finset.mem_range.mp hi
      · simp [f]
    · rintro ⟨i, hi, rfl⟩
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_range.mpr ?_, ?_⟩
      · exact_mod_cast hi
      · simp [f]
  have hle := hf (U : Set ℕ) hsub ⟨a, d, hcard, hterms⟩
  have : k ≤ 1 := by exact_mod_cast hle
  omega

theorem m1_free_of_no_pos_ap {S : Finset ℕ} {k : ℕ}
    (hf : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    (S : Set ℕ).IsAPOfLengthFree k := by
  intro T hT hprog
  obtain ⟨a, d, hcardT, hterms⟩ := hprog
  by_cases hd : d = 0
  · have hsub : T ⊆ {a} := by
      intro x hx
      rw [hterms] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simp [hd]
    have hs : T.Subsingleton := Set.subsingleton_of_subset_singleton hsub
    have hle : ENat.card T ≤ 1 :=
      (ENat.card_le_one_iff_subsingleton T).mpr ((Set.subsingleton_coe T).mpr hs)
    simpa only [hcardT] using hle
  · exfalso
    apply hf
    refine ⟨a, d, Nat.pos_of_ne_zero hd, ?_⟩
    intro i hi
    apply hT
    rw [hterms]
    refine ⟨i, ?_, ?_⟩
    · exact_mod_cast hi
    · simp
theorem m1_half_embed (k N : ℕ) (hk : 1 < k) (hN : 0 < N)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    ∃ A : Finset (ZMod (2 * N)),
      (A : Set (ZMod (2 * N))).IsAPOfLengthFree k ∧ A.card = S.card := by
  classical
  letI : NeZero (2 * N) := ⟨by omega⟩
  have hinj {u v : ℕ} (hu : u < 2 * N) (hv : v < 2 * N)
      (he : (u : ZMod (2 * N)) = (v : ZMod (2 * N))) : u = v := by
    have hh := (ZMod.natCast_eq_natCast_iff' u v (2 * N)).mp he
    simpa only [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using hh
  let A := S.image (fun x => ((x - 1 : ℕ) : ZMod (2 * N)))
  have hcard : A.card = S.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have hxI := Finset.mem_Icc.mp (hS hx)
    have hyI := Finset.mem_Icc.mp (hS hy)
    have he' := hinj (by omega) (by omega) he
    omega
  refine ⟨A, ?_, hcard⟩
  intro U hU hprog
  obtain ⟨a, g, hcardU, hterms⟩ := hprog
  by_cases hg : g = 0
  · have hsub : U ⊆ {a} := by
      intro z hz
      rw [hterms] at hz
      obtain ⟨i, hi, rfl⟩ := hz
      simp [hg]
    have hs : U.Subsingleton := Set.subsingleton_of_subset_singleton hsub
    have hle : ENat.card U ≤ 1 :=
      (ENat.card_le_one_iff_subsingleton U).mpr ((Set.subsingleton_coe U).mpr hs)
    simpa only [hcardU] using hle
  · exfalso
    have hall : ∀ i < k, a + (i : ZMod (2 * N)) * g ∈ A := by
      intro i hi
      apply hU
      rw [hterms]
      refine ⟨i, ?_, ?_⟩
      · exact_mod_cast hi
      · simp only [nsmul_eq_mul]
    have hchoose : ∀ i : ℕ, ∃ x : ℕ, i < k →
        x ∈ S ∧ ((x - 1 : ℕ) : ZMod (2 * N)) = a + (i : ZMod (2 * N)) * g := by
      intro i
      by_cases hi : i < k
      · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (hall i hi)
        exact ⟨x, fun _ => ⟨hx, he⟩⟩
      · exact ⟨0, fun h => False.elim (hi h)⟩
    choose x hx using hchoose
    let y : ℕ → ℕ := fun i => x i - 1
    have hys : ∀ i < k, y i + 1 ∈ S := by
      intro i hi
      have hxi : 1 ≤ x i := (Finset.mem_Icc.mp (hS (hx i hi).1)).1
      dsimp only [y]
      rw [Nat.sub_add_cancel hxi]
      exact (hx i hi).1
    have hybound : ∀ i < k, y i < N := by
      intro i hi
      have hxi := Finset.mem_Icc.mp (hS (hx i hi).1)
      dsimp only [y]
      omega
    have hycast : ∀ i < k, (y i : ZMod (2 * N)) = a + (i : ZMod (2 * N)) * g :=
      fun i hi => (hx i hi).2
    have hrec (i : ℕ) (hi : i + 2 < k) : y i + y (i + 2) = 2 * y (i + 1) := by
      apply hinj
        (by have h0 := hybound i (by omega); have h2 := hybound (i + 2) hi; omega)
        (by have h1 := hybound (i + 1) (by omega); omega)
      push_cast
      rw [hycast i (by omega), hycast (i + 2) hi, hycast (i + 1) (by omega)]
      push_cast
      ring
    have hy01 : y 0 ≠ y 1 := by
      intro h
      have hc := congrArg (fun z : ℕ => (z : ZMod (2 * N))) h
      rw [hycast 0 (by omega), hycast 1 hk] at hc
      have he : a + g = a + 0 := by simpa using hc.symm
      exact hg (add_left_cancel he)
    have hlin : ∀ i < k, (y i : ℤ) =
        (y 0 : ℤ) + (i : ℤ) * ((y 1 : ℤ) - (y 0 : ℤ)) := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro hi
        by_cases hi0 : i = 0
        · subst i
          ring
        by_cases hi1 : i = 1
        · subst i
          ring
        obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
        have h0 := ih n (by omega) (by omega)
        have h1 := ih (n + 1) (by omega) (by omega)
        have hr : (y n : ℤ) + (y (n + 2) : ℤ) = 2 * (y (n + 1) : ℤ) := by
          exact_mod_cast hrec n hi
        push_cast at h1 ⊢
        nlinarith only [h0, h1, hr]
    rcases lt_or_gt_of_ne hy01 with hlt | hgt
    · apply m1_no_pos_ap hk hf
      refine ⟨y 0 + 1, y 1 - y 0, Nat.sub_pos_of_lt hlt, ?_⟩
      intro i hi
      have hh := hlin i hi
      have hs : ((y 1 - y 0 : ℕ) : ℤ) = (y 1 : ℤ) - (y 0 : ℤ) :=
        Nat.cast_sub hlt.le
      have he : (y 0 : ℤ) + 1 + (i : ℤ) * ((y 1 - y 0 : ℕ) : ℤ) =
          (y i : ℤ) + 1 := by
        rw [hs]
        linarith only [hh]
      have he' : y 0 + 1 + i * (y 1 - y 0) = y i + 1 := by exact_mod_cast he
      rw [he']
      exact hys i hi
    · apply m1_no_pos_ap hk hf
      refine ⟨y (k - 1) + 1, y 0 - y 1, Nat.sub_pos_of_lt hgt, ?_⟩
      intro i hi
      have hlast := hlin (k - 1) (by omega)
      have hval := hlin (k - 1 - i) (by omega)
      have hindex : ((k - 1 - i : ℕ) : ℤ) =
          ((k - 1 : ℕ) : ℤ) - (i : ℤ) := Nat.cast_sub (by omega)
      rw [hindex] at hval
      have hs : ((y 0 - y 1 : ℕ) : ℤ) = (y 0 : ℤ) - (y 1 : ℤ) :=
        Nat.cast_sub hgt.le
      have he : (y (k - 1) : ℤ) + 1 + (i : ℤ) * ((y 0 - y 1 : ℕ) : ℤ) =
          (y (k - 1 - i) : ℤ) + 1 := by
        rw [hs]
        nlinarith only [hlast, hval]
      have he' : y (k - 1) + 1 + i * (y 0 - y 1) = y (k - 1 - i) + 1 := by
        exact_mod_cast he
      rw [he']
      exact hys (k - 1 - i) (by omega)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R1.H2 := by
  classical
  intro k j hk
  let N : ℕ := 2 ^ j
  have hN : 0 < N := by dsimp [N]; positivity
  let F := (Finset.Icc 1 N).powerset.filter
    (fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k)
  have hemp : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    apply m1_free_of_no_pos_ap (S := ∅) (k := k)
    rintro ⟨a, d, hd, hall⟩
    simpa using hall 0 (by omega)
  have hF : (∅ : Finset ℕ) ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), hemp⟩
  obtain ⟨S, hSF, hmax⟩ := Finset.exists_max_image F Finset.card ⟨∅, hF⟩
  have hSF' := Finset.mem_filter.mp hSF
  have hS : S ⊆ Finset.Icc 1 N := Finset.mem_powerset.mp hSF'.1
  obtain ⟨A, hAf, hAc⟩ := m1_half_embed k N (by omega) hN S hS hSF'.2
  refine ⟨A, hAf, ?_⟩
  rw [hAc]
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro b ⟨T, hT, hTf, rfl⟩
  exact hmax T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT, hTf⟩)
