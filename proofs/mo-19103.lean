import OMAStatements.S_mo_19103
import Mathlib.Tactic.Ring

open Finset OMA.S_mo_19103

private lemma mat_conj_pow {R : Type*} [CommRing R] {r : ℕ}
    (M a a_inv : Matrix (Fin r) (Fin r) R)
    (ha_inv : a * a_inv = 1) (hinv_a : a_inv * a = 1) (n : ℕ) :
    (a_inv * M * a) ^ n = a_inv * M ^ n * a := by
  induction n with
  | zero =>
    simp only [pow_zero, Matrix.mul_one, hinv_a]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc a_inv * M ^ k * a * (a_inv * M * a)
        = a_inv * M ^ k * (a * a_inv) * M * a := by simp only [Matrix.mul_assoc]
      _ = a_inv * (M ^ k * M) * a := by rw [ha_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma ba_pow_succ {R : Type*} [CommRing R] {r : ℕ}
    (a b : Matrix (Fin r) (Fin r) R) (k : ℕ) :
    (b * a) ^ (k + 1) = b * (a * b) ^ k * a := by
  induction k with
  | zero => simp only [Nat.zero_add, pow_zero, pow_one, Matrix.mul_one]
  | succ j ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]

private lemma filter_erase_self {m : ℕ} (i : Fin m) (S : Finset (Fin m)) :
    (S.erase i).filter (· < i) = S.filter (· < i) := by
  ext k
  simp only [mem_filter, mem_erase]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨ne_of_lt h.2, h.1⟩, h.2⟩⟩

private lemma filter_insert_self {m : ℕ} (i : Fin m) (S : Finset (Fin m)) :
    (insert i S).filter (· < i) = S.filter (· < i) := by
  ext k
  simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨rfl | hk, hlt⟩
    · exact absurd hlt (lt_irrefl _)
    · exact ⟨hk, hlt⟩
  · rintro ⟨hk, hlt⟩
    exact ⟨Or.inr hk, hlt⟩

private lemma filter_erase_of_lt {m : ℕ} {i j : Fin m} {S : Finset (Fin m)}
    (hi : i ∈ S) (hij : i < j) :
    ((S.erase i).filter (· < j)).card + 1 = (S.filter (· < j)).card := by
  have hEq : insert i ((S.erase i).filter (· < j)) = S.filter (· < j) := by
    ext k
    simp only [mem_insert, mem_filter, mem_erase]
    constructor
    · rintro (rfl | ⟨⟨_, hk⟩, hlt⟩)
      · exact ⟨hi, hij⟩
      · exact ⟨hk, hlt⟩
    · rintro ⟨hk, hlt⟩
      by_cases hki : k = i
      · exact Or.inl hki
      · exact Or.inr ⟨⟨hki, hk⟩, hlt⟩
  have hnot : i ∉ (S.erase i).filter (· < j) := by
    simp only [mem_filter, mem_erase, not_and]
    intro h
    exact absurd rfl h.1
  rw [← hEq, card_insert_of_notMem hnot]

private lemma filter_erase_of_gt {m : ℕ} {i j : Fin m} {S : Finset (Fin m)}
    (hij : j < i) :
    (S.erase i).filter (· < j) = S.filter (· < j) := by
  ext k
  simp only [mem_filter, mem_erase]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨ne_of_lt (lt_trans h.2 hij), h.1⟩, h.2⟩⟩

private lemma filter_insert_of_lt {m : ℕ} {i j : Fin m} {S : Finset (Fin m)}
    (hi : i ∉ S) (hij : i < j) :
    ((insert i S).filter (· < j)).card = (S.filter (· < j)).card + 1 := by
  have hEq : (insert i S).filter (· < j) = insert i (S.filter (· < j)) := by
    ext k
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨rfl | hk, hlt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hk, hlt⟩
    · rintro (rfl | ⟨hk, hlt⟩)
      · exact ⟨Or.inl rfl, hij⟩
      · exact ⟨Or.inr hk, hlt⟩
  have hnot : i ∉ S.filter (· < j) := fun h => hi (mem_filter.mp h).1
  rw [hEq, card_insert_of_notMem hnot]

private lemma filter_insert_of_gt {m : ℕ} {i j : Fin m} {S : Finset (Fin m)}
    (hij : j < i) :
    (insert i S).filter (· < j) = S.filter (· < j) := by
  ext k
  simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨rfl | hk, hlt⟩
    · exact absurd (lt_trans hlt hij) (lt_irrefl _)
    · exact ⟨hk, hlt⟩
  · rintro ⟨hk, hlt⟩
    exact ⟨Or.inr hk, hlt⟩

private lemma neg_one_pow_succ_eq {R : Type*} [CommRing R] {a b : ℕ} (h : a + 1 = b) :
    (-1 : R) ^ a = -((-1 : R) ^ b) := by
  rw [← h, pow_succ]
  ring

private lemma sum_offDiag_skew {R : Type*} [CommRing R] {m : ℕ}
    (T : Finset (Fin m)) (f : Fin m → Fin m → R)
    (hskew : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → f i j + f j i = 0) :
    ∑ i ∈ T, ∑ j ∈ T.erase i, f i j = 0 := by
  have h1 : ∑ i ∈ T, ∑ j ∈ T.erase i, f i j = ∑ p ∈ T.offDiag, f p.1 p.2 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p => (p.1, p.2)) (fun p => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      simp only [mem_sigma, mem_erase] at hp
      exact mem_offDiag.mpr ⟨hp.1, hp.2.2, hp.2.1.symm⟩
    · rintro ⟨i, j⟩ hp
      simp only [mem_offDiag] at hp
      exact mem_sigma.mpr ⟨hp.1, mem_erase.mpr ⟨hp.2.2.symm, hp.2.1⟩⟩
    · rintro ⟨i, j⟩ _; rfl
    · rintro ⟨i, j⟩ _; rfl
    · rintro ⟨i, j⟩ _; rfl
  rw [h1]
  have hpart : T.offDiag = T.offDiag.filter (fun p => p.1 < p.2) ∪
      T.offDiag.filter (fun p => p.2 < p.1) := by
    ext ⟨i, j⟩
    simp only [mem_union, mem_filter, mem_offDiag]
    constructor
    · rintro ⟨hi, hj, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨hi, hj, hne⟩, hlt⟩
      · exact Or.inr ⟨⟨hi, hj, hne⟩, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint (T.offDiag.filter (fun p => p.1 < p.2))
      (T.offDiag.filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    exact absurd (lt_trans (mem_filter.mp h1).2 (mem_filter.mp h2).2) (lt_irrefl _)
  rw [hpart, Finset.sum_union hdisj]
  have hswap : ∑ p ∈ T.offDiag.filter (fun p => p.2 < p.1), f p.1 p.2 =
      ∑ p ∈ T.offDiag.filter (fun p => p.1 < p.2), f p.2 p.1 := by
    refine Finset.sum_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      simp only [mem_filter, mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
    · rintro ⟨i, j⟩ hp
      simp only [mem_filter, mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
    · rintro ⟨i, j⟩ _; rfl
    · rintro ⟨i, j⟩ _; rfl
    · rintro ⟨i, j⟩ _; rfl
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero ?_
  rintro ⟨i, j⟩ hp
  simp only [mem_filter, mem_offDiag] at hp
  exact hskew i hp.1.1 j hp.1.2.1 hp.1.2.2

private lemma extWedge_sq {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin m → R) (ω : Finset (Fin m) → R) (S : Finset (Fin m)) :
    extWedge v (extWedge v ω) S = 0 := by
  simp only [extWedge, Finset.mul_sum]
  refine sum_offDiag_skew S
    (fun i j => (-1 : R) ^ (S.filter (· < i)).card * v i *
      ((-1 : R) ^ ((S.erase i).filter (· < j)).card * v j * ω ((S.erase i).erase j))) ?_
  intro i hi j hj hne
  rw [Finset.erase_right_comm]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := neg_one_pow_succ_eq (R := R) (filter_erase_of_lt hi hlt)
    have h2 := filter_erase_of_gt (S := S) hlt
    rw [h1, h2]
    ring
  · have h1 := filter_erase_of_gt (S := S) hgt
    have h2 := neg_one_pow_succ_eq (R := R) (filter_erase_of_lt hj hgt)
    rw [h1, h2]
    ring

private lemma extContract_sq {R : Type*} [CommRing R] {m : ℕ}
    (φ : Fin m → R) (ω : Finset (Fin m) → R) (S : Finset (Fin m)) :
    extContract φ (extContract φ ω) S = 0 := by
  simp only [extContract, Finset.mul_sum]
  have hset : ∀ i ∈ (Finset.univ \ S),
      Finset.univ \ insert i S = (Finset.univ \ S).erase i := by
    intro i _
    ext j
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_erase, not_or]
  have hrew : ∑ i ∈ Finset.univ \ S,
      ∑ j ∈ Finset.univ \ insert i S,
        (-1 : R) ^ (S.filter (· < i)).card * φ i *
          ((-1 : R) ^ ((insert i S).filter (· < j)).card * φ j * ω (insert j (insert i S))) =
      ∑ i ∈ Finset.univ \ S,
      ∑ j ∈ (Finset.univ \ S).erase i,
        (-1 : R) ^ (S.filter (· < i)).card * φ i *
          ((-1 : R) ^ ((insert i S).filter (· < j)).card * φ j * ω (insert j (insert i S))) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [hset i hi]
  rw [hrew]
  refine sum_offDiag_skew (Finset.univ \ S)
    (fun i j => (-1 : R) ^ (S.filter (· < i)).card * φ i *
      ((-1 : R) ^ ((insert i S).filter (· < j)).card * φ j * ω (insert j (insert i S)))) ?_
  intro i hi j hj hne
  have hiS : i ∉ S := (mem_sdiff.mp hi).2
  have hjS : j ∉ S := (mem_sdiff.mp hj).2
  rw [Finset.insert_comm j i S]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := filter_insert_of_lt hiS hlt
    have h2 := filter_insert_of_gt (S := S) hlt
    rw [h1, h2, pow_succ]
    ring
  · have h1 := filter_insert_of_gt (S := S) hgt
    have h2 := filter_insert_of_lt hjS hgt
    rw [h1, h2, pow_succ]
    ring

private lemma extWedge_add {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin m → R) (ω₁ ω₂ : Finset (Fin m) → R) (S : Finset (Fin m)) :
    extWedge v (fun T => ω₁ T + ω₂ T) S = extWedge v ω₁ S + extWedge v ω₂ S := by
  simp only [extWedge, mul_add, Finset.sum_add_distrib]

private lemma extContract_add {R : Type*} [CommRing R] {m : ℕ}
    (φ : Fin m → R) (ω₁ ω₂ : Finset (Fin m) → R) (S : Finset (Fin m)) :
    extContract φ (fun T => ω₁ T + ω₂ T) S = extContract φ ω₁ S + extContract φ ω₂ S := by
  simp only [extContract, mul_add, Finset.sum_add_distrib]

private lemma koszul_anticomm {R : Type*} [CommRing R] {m : ℕ}
    (v φ : Fin m → R) (ω : Finset (Fin m) → R) (S : Finset (Fin m)) :
    extWedge v (extContract φ ω) S + extContract φ (extWedge v ω) S =
      (∑ i : Fin m, φ i * v i) * ω S := by
  have h1 : extWedge v (extContract φ ω) S =
      (∑ i ∈ S, φ i * v i) * ω S +
      ∑ i ∈ S, ∑ j ∈ Finset.univ \ S,
        (-1 : R) ^ (S.filter (· < i)).card * v i *
          ((-1 : R) ^ ((S.erase i).filter (· < j)).card * φ j * ω (insert j (S.erase i))) := by
    simp only [extWedge, extContract]
    have hsplit : ∀ i ∈ S,
        (-1 : R) ^ (S.filter (· < i)).card * v i *
          ∑ j ∈ Finset.univ \ S.erase i,
            (-1 : R) ^ ((S.erase i).filter (· < j)).card * φ j * ω (insert j (S.erase i)) =
        φ i * v i * ω S +
        ∑ j ∈ Finset.univ \ S,
          (-1 : R) ^ (S.filter (· < i)).card * v i *
            ((-1 : R) ^ ((S.erase i).filter (· < j)).card * φ j * ω (insert j (S.erase i))) := by
      intro i hi
      have hdom : Finset.univ \ S.erase i = insert i (Finset.univ \ S) := by
        ext k
        simp only [mem_sdiff, mem_univ, true_and, mem_erase, mem_insert, not_and]
        constructor
        · intro hk
          by_cases hki : k = i
          · exact Or.inl hki
          · exact Or.inr (fun hks => hk hki hks)
        · rintro (rfl | hk)
          · intro h; exact absurd rfl h
          · intro _ hks; exact hk hks
      have hni : i ∉ Finset.univ \ S := by simp only [mem_sdiff, mem_univ, true_and, not_not]; exact hi
      rw [hdom, Finset.sum_insert hni, mul_add, Finset.mul_sum, filter_erase_self, Finset.insert_erase hi]
      have hsq : ((-1 : R) ^ (S.filter (· < i)).card) * ((-1 : R) ^ (S.filter (· < i)).card) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      congr 1
      calc (-1 : R) ^ (S.filter (· < i)).card * v i *
            ((-1 : R) ^ (S.filter (· < i)).card * φ i * ω S)
          = ((-1 : R) ^ (S.filter (· < i)).card * (-1 : R) ^ (S.filter (· < i)).card) *
              (φ i * v i * ω S) := by ring
        _ = φ i * v i * ω S := by rw [hsq, one_mul]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
  have h2 : extContract φ (extWedge v ω) S =
      (∑ j ∈ Finset.univ \ S, φ j * v j) * ω S +
      ∑ i ∈ S, ∑ j ∈ Finset.univ \ S,
        (-1 : R) ^ (S.filter (· < j)).card * φ j *
          ((-1 : R) ^ ((insert j S).filter (· < i)).card * v i * ω ((insert j S).erase i)) := by
    simp only [extContract, extWedge]
    have hsplit : ∀ j ∈ Finset.univ \ S,
        (-1 : R) ^ (S.filter (· < j)).card * φ j *
          ∑ i ∈ insert j S,
            (-1 : R) ^ ((insert j S).filter (· < i)).card * v i * ω ((insert j S).erase i) =
        φ j * v j * ω S +
        ∑ i ∈ S,
          (-1 : R) ^ (S.filter (· < j)).card * φ j *
            ((-1 : R) ^ ((insert j S).filter (· < i)).card * v i * ω ((insert j S).erase i)) := by
      intro j hj
      have hjS : j ∉ S := (mem_sdiff.mp hj).2
      rw [Finset.sum_insert hjS, mul_add, Finset.mul_sum, filter_insert_self, Finset.erase_insert hjS]
      have hsq : ((-1 : R) ^ (S.filter (· < j)).card) * ((-1 : R) ^ (S.filter (· < j)).card) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      congr 1
      calc (-1 : R) ^ (S.filter (· < j)).card * φ j *
            ((-1 : R) ^ (S.filter (· < j)).card * v j * ω S)
          = ((-1 : R) ^ (S.filter (· < j)).card * (-1 : R) ^ (S.filter (· < j)).card) *
              (φ j * v j * ω S) := by ring
        _ = φ j * v j * ω S := by rw [hsq, one_mul]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
  have hcross :
      (∑ i ∈ S, ∑ j ∈ Finset.univ \ S,
        (-1 : R) ^ (S.filter (· < i)).card * v i *
          ((-1 : R) ^ ((S.erase i).filter (· < j)).card * φ j * ω (insert j (S.erase i)))) +
      (∑ i ∈ S, ∑ j ∈ Finset.univ \ S,
        (-1 : R) ^ (S.filter (· < j)).card * φ j *
          ((-1 : R) ^ ((insert j S).filter (· < i)).card * v i * ω ((insert j S).erase i))) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero ?_
    intro i hi
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero ?_
    intro j hj
    have hjS : j ∉ S := (mem_sdiff.mp hj).2
    have hne : i ≠ j := fun h => hjS (h ▸ hi)
    have hset : insert j (S.erase i) = (insert j S).erase i := by
      ext k
      simp only [mem_insert, mem_erase]
      constructor
      · rintro (rfl | ⟨hki, hk⟩)
        · exact ⟨hne.symm, Or.inl rfl⟩
        · exact ⟨hki, Or.inr hk⟩
      · rintro ⟨hki, rfl | hk⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hki, hk⟩
    rw [hset]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha := neg_one_pow_succ_eq (R := R) (filter_erase_of_lt hi hlt)
      have hb := filter_insert_of_gt (S := S) hlt
      rw [ha, hb]
      ring
    · have ha := filter_erase_of_gt (S := S) hgt
      have hb := filter_insert_of_lt hjS hgt
      rw [ha, hb, pow_succ]
      ring
  have hdiag : (∑ i ∈ S, φ i * v i) + (∑ j ∈ Finset.univ \ S, φ j * v j) =
      ∑ i : Fin m, φ i * v i := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  rw [h1, h2]
  calc (∑ i ∈ S, φ i * v i) * ω S +
        (∑ i ∈ S, ∑ j ∈ Finset.univ \ S,
          (-1 : R) ^ (S.filter (· < i)).card * v i *
            ((-1 : R) ^ ((S.erase i).filter (· < j)).card * φ j * ω (insert j (S.erase i)))) +
        ((∑ j ∈ Finset.univ \ S, φ j * v j) * ω S +
        (∑ i ∈ S, ∑ j ∈ Finset.univ \ S,
          (-1 : R) ^ (S.filter (· < j)).card * φ j *
            ((-1 : R) ^ ((insert j S).filter (· < i)).card * v i * ω ((insert j S).erase i))))
      = ((∑ i ∈ S, φ i * v i) + (∑ j ∈ Finset.univ \ S, φ j * v j)) * ω S +
        ((∑ i ∈ S, ∑ j ∈ Finset.univ \ S,
          (-1 : R) ^ (S.filter (· < i)).card * v i *
            ((-1 : R) ^ ((S.erase i).filter (· < j)).card * φ j * ω (insert j (S.erase i)))) +
        (∑ i ∈ S, ∑ j ∈ Finset.univ \ S,
          (-1 : R) ^ (S.filter (· < j)).card * φ j *
            ((-1 : R) ^ ((insert j S).filter (· < i)).card * v i * ω ((insert j S).erase i)))) := by ring
    _ = (∑ i : Fin m, φ i * v i) * ω S := by rw [hdiag, hcross, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_19103.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ r F₂ a a_inv ha_inv hinv_a n
    refine ⟨mat_conj_pow F₂ a a_inv ha_inv hinv_a n, ?_⟩
    have hneg : -(a_inv * F₂ * a) = a_inv * (-F₂) * a := by
      simp only [Matrix.mul_neg, Matrix.neg_mul]
    rw [hneg, mat_conj_pow (-F₂) a a_inv ha_inv hinv_a n]
    rw [Matrix.trace_mul_comm (a_inv * (-F₂) ^ n) a, ← Matrix.mul_assoc, ha_inv, Matrix.one_mul,
      sub_self]
  · intro R _ r
    refine ⟨?_, ?_, ?_⟩
    · intro P₁ S₁ P₂ S₂
      simp only [superTrace, blockMul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [Matrix.trace_mul_comm P₁ P₂, Matrix.trace_mul_comm S₁ S₂, sub_self]
    · intro Q₁ R₁ Q₂ R₂
      simp only [superTrace, blockMul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [Matrix.trace_mul_comm Q₁ R₂, Matrix.trace_mul_comm Q₂ R₁]
      ring
    · intro a b
      refine ⟨by simp only [blockMul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add], ?_⟩
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
      simp only [superTrace]
      rw [ba_pow_succ a b k, Matrix.trace_mul_comm (b * (a * b) ^ k) a, ← Matrix.mul_assoc,
        ← pow_succ', sub_self]
  · intro R _ m v φ ω
    refine ⟨extWedge_sq v ω, extContract_sq φ ω, ?_, ?_, ?_⟩
    · intro S
      change extWedge v (fun T => extWedge v ω T + extContract φ ω T) S +
        extContract φ (fun T => extWedge v ω T + extContract φ ω T) S = _
      rw [extWedge_add, extContract_add, extWedge_sq, extContract_sq, zero_add, add_zero]
      exact koszul_anticomm v φ ω S
    · intro heven T hT
      simp only [koszulOp, extWedge, extContract]
      have hw : ∑ i ∈ T, (-1 : R) ^ (T.filter (· < i)).card * v i * ω (T.erase i) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        have hcard : (T.erase i).card = T.card - 1 := Finset.card_erase_of_mem hi
        have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨i, hi⟩
        have hodd : (T.erase i).card % 2 = 1 := by omega
        rw [heven _ hodd, mul_zero]
      have hc : ∑ i ∈ Finset.univ \ T,
          (-1 : R) ^ (T.filter (· < i)).card * φ i * ω (insert i T) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        have hni : i ∉ T := (mem_sdiff.mp hi).2
        have hcard : (insert i T).card = T.card + 1 := Finset.card_insert_of_notMem hni
        have hodd : (insert i T).card % 2 = 1 := by omega
        rw [heven _ hodd, mul_zero]
      rw [hw, hc, add_zero]
    · intro hodd T hT
      simp only [koszulOp, extWedge, extContract]
      have hw : ∑ i ∈ T, (-1 : R) ^ (T.filter (· < i)).card * v i * ω (T.erase i) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        have hcard : (T.erase i).card = T.card - 1 := Finset.card_erase_of_mem hi
        have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨i, hi⟩
        have hev : (T.erase i).card % 2 = 0 := by omega
        rw [hodd _ hev, mul_zero]
      have hc : ∑ i ∈ Finset.univ \ T,
          (-1 : R) ^ (T.filter (· < i)).card * φ i * ω (insert i T) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        have hni : i ∉ T := (mem_sdiff.mp hi).2
        have hcard : (insert i T).card = T.card + 1 := Finset.card_insert_of_notMem hni
        have hev : (insert i T).card % 2 = 0 := by omega
        rw [hodd _ hev, mul_zero]
      rw [hw, hc, add_zero]
  · intro R _ m u
    have hprod : koszulCh u = ∏ i : Fin m, (1 - u i) := by
      have h1 : ∏ i : Fin m, (1 - u i) = ∏ i ∈ (Finset.univ : Finset (Fin m)), (1 + (-u i)) := by
        refine Finset.prod_congr rfl ?_
        intro i _
        rw [sub_eq_add_neg]
      rw [h1, Finset.prod_one_add]
      simp only [koszulCh, Finset.powerset_univ]
      refine Finset.sum_congr rfl ?_
      intro S _
      rw [Finset.prod_neg]
    refine ⟨hprod, ?_⟩
    intro x t hxt
    rw [hprod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => hxt i)
