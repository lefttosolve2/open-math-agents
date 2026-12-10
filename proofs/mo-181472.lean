import OMAStatements.S_mo_181472

/-!
# MathOverflow 181472: Discriminant of smooth quartic del Pezzo surface in P^4 (Proof)

Source: https://mathoverflow.net/questions/181472
Title: discriminant of smooth quartic del Pezzo surface in P^4
-/

namespace OMA.P_mo_181472

open OMA.S_mo_181472

/-! ### Part 1: Pigeonhole / surjectivity for injective maps Fin 5 -> Fin 5 -/

private theorem fin5_surj_of_inj (f : Fin 5 -> Fin 5)
    (hinj : ∀ a b : Fin 5, f a = f b -> a = b) :
    ∀ y : Fin 5, ∃ x : Fin 5, f x = y := by
  intro y
  by_contra hnone
  have hne : ∀ x : Fin 5, f x ≠ y := fun x hx => hnone ⟨x, hx⟩
  -- Five distinct elements of Fin 5 cannot all avoid y
  have hcard : ∀ (a b c d e : Fin 5),
      a ≠ b -> a ≠ c -> a ≠ d -> a ≠ e ->
      b ≠ c -> b ≠ d -> b ≠ e ->
      c ≠ d -> c ≠ e -> d ≠ e ->
      y = a ∨ y = b ∨ y = c ∨ y = d ∨ y = e := by
    intro a b c d e
    match y, a, b, c, d, e with
    | ⟨yv, hy⟩, ⟨av, ha⟩, ⟨bv, hb⟩, ⟨cv, hc⟩, ⟨dv, hd⟩, ⟨ev, he⟩ =>
      intro hab hac had hae hbc hbd hbe hcd hce hde
      have h1 : av ≠ bv := fun h => hab (Fin.ext h)
      have h2 : av ≠ cv := fun h => hac (Fin.ext h)
      have h3 : av ≠ dv := fun h => had (Fin.ext h)
      have h4 : av ≠ ev := fun h => hae (Fin.ext h)
      have h5 : bv ≠ cv := fun h => hbc (Fin.ext h)
      have h6 : bv ≠ dv := fun h => hbd (Fin.ext h)
      have h7 : bv ≠ ev := fun h => hbe (Fin.ext h)
      have h8 : cv ≠ dv := fun h => hcd (Fin.ext h)
      have h9 : cv ≠ ev := fun h => hce (Fin.ext h)
      have h10 : dv ≠ ev := fun h => hde (Fin.ext h)
      have hor : yv = av ∨ yv = bv ∨ yv = cv ∨ yv = dv ∨ yv = ev := by omega
      rcases hor with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hor := hcard (f 0) (f 1) (f 2) (f 3) (f 4)
    (fun h => by have := hinj 0 1 h; exact absurd this (by decide))
    (fun h => by have := hinj 0 2 h; exact absurd this (by decide))
    (fun h => by have := hinj 0 3 h; exact absurd this (by decide))
    (fun h => by have := hinj 0 4 h; exact absurd this (by decide))
    (fun h => by have := hinj 1 2 h; exact absurd this (by decide))
    (fun h => by have := hinj 1 3 h; exact absurd this (by decide))
    (fun h => by have := hinj 1 4 h; exact absurd this (by decide))
    (fun h => by have := hinj 2 3 h; exact absurd this (by decide))
    (fun h => by have := hinj 2 4 h; exact absurd this (by decide))
    (fun h => by have := hinj 3 4 h; exact absurd this (by decide))
  rcases hor with h | h | h | h | h
  · exact hne 0 h.symm
  · exact hne 1 h.symm
  · exact hne 2 h.symm
  · exact hne 3 h.symm
  · exact hne 4 h.symm

/-! ### Part 2: 5 distinct discriminant roots <-> pairwise distinct eigenvalues -/

private theorem disc_zero_exists_idx {K : Type} [Field K] {lam : Vec5 K} {a b : K}
    (h : pencilDiscriminant lam a b = 0) : ∃ i : Fin 5, a + b * lam i = 0 := by
  dsimp [pencilDiscriminant] at h
  rcases mul_eq_zero.mp h with h0123 | h4
  · rcases mul_eq_zero.mp h0123 with h012 | h3
    · rcases mul_eq_zero.mp h012 with h01 | h2
      · rcases mul_eq_zero.mp h01 with h0 | h1
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
  · exact ⟨4, h4⟩

private theorem hasFiveDistinctDiscRoots_iff_pairwiseDistinct (K : Type) [Field K]
    (lam : Vec5 K) : HasFiveDistinctDiscRoots lam ↔ PairwiseDistinct lam := by
  constructor
  · rintro ⟨r, _, hdisc, hnonprop⟩
    have hex : ∀ k : Fin 5, ∃ i : Fin 5, (r k).1 + (r k).2 * lam i = 0 :=
      fun k => disc_zero_exists_idx (hdisc k)
    choose f hf using hex
    have hlam_ne : ∀ a b : Fin 5, a ≠ b -> lam (f a) ≠ lam (f b) := by
      intro a b hab heq
      have hdet : (r a).1 * (r b).2 - (r a).2 * (r b).1 = 0 := by
        have ha := hf a
        have hb := hf b
        rw [heq] at ha
        calc (r a).1 * (r b).2 - (r a).2 * (r b).1
            = ((r a).1 + (r a).2 * lam (f b)) * (r b).2 -
              (r a).2 * ((r b).1 + (r b).2 * lam (f b)) := by ring
          _ = 0 * (r b).2 - (r a).2 * 0 := by rw [ha, hb]
          _ = 0 := by ring
      exact hnonprop a b hab hdet
    have hinj : ∀ a b : Fin 5, f a = f b -> a = b := by
      intro a b hfab
      by_contra hab
      exact hlam_ne a b hab (congrArg lam hfab)
    have hsurj := fin5_surj_of_inj f hinj
    intro i j hij
    rcases hsurj i with ⟨a, ha⟩
    rcases hsurj j with ⟨b, hb⟩
    have hab : a ≠ b := fun h => hij (by rw [← ha, ← hb, h])
    rw [← ha, ← hb]
    exact hlam_ne a b hab
  · intro hdist
    refine ⟨fun k => (-lam k, 1), ?_, ?_, ?_⟩
    · intro _; exact Or.inr one_ne_zero
    · intro k
      dsimp [pencilDiscriminant]
      have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
        match k with
        | ⟨0, _⟩ => exact Or.inl rfl
        | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
        | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
        | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | ⟨4, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> ring
    · intro i j hij
      dsimp
      intro h0
      apply hdist i j hij
      calc lam i = lam j - (-lam i * 1 - 1 * -lam j) := by ring
        _ = lam j - 0 := by rw [h0]
        _ = lam j := by ring

/-! ### Part 3: Smoothness of base locus <-> pairwise distinct eigenvalues -/

private theorem pairwiseDistinct_implies_smooth (K : Type) [Field K] (lam : Vec5 K)
    (h2 : (2 : K) ≠ 0) (hdist : PairwiseDistinct lam) : IsSmoothBaseLocus lam := by
  intro x ⟨⟨i0, hi0⟩, hq0, _⟩
  by_contra hnot
  have hminor0 : ∀ i j : Fin 5, jacobianMinor lam x i j = 0 := by
    intro i j
    by_contra hne
    exact hnot ⟨i, j, hne⟩
  have hzero_other : ∀ j : Fin 5, j ≠ i0 -> x j = 0 := by
    intro j hji
    have hm := hminor0 i0 j
    dsimp [jacobianMinor] at hm
    have hfac : ((2 : K) * 2) * x i0 * x j * (lam j - lam i0) = 0 := by
      calc ((2 : K) * 2) * x i0 * x j * (lam j - lam i0)
          = (2 * x i0) * (2 * lam j * x j) - (2 * x j) * (2 * lam i0 * x i0) := by ring
        _ = 0 := hm
    have h4 : (2 : K) * 2 ≠ 0 := mul_ne_zero h2 h2
    have hdiff : lam j - lam i0 ≠ 0 := sub_ne_zero.mpr (hdist j i0 hji)
    have h1 : ((2 : K) * 2) * x i0 * x j = 0 := (mul_eq_zero.mp hfac).resolve_right hdiff
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero h4 hi0)
  dsimp [quadric0] at hq0
  have hsq0 : x i0 * x i0 = 0 := by
    match i0, hi0, hzero_other with
    | ⟨0, _⟩, _, hz =>
      have h1 := hz 1 (by intro h; cases h)
      have h2' := hz 2 (by intro h; cases h)
      have h3 := hz 3 (by intro h; cases h)
      have h4 := hz 4 (by intro h; cases h)
      calc x 0 * x 0 = x 0 * x 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 := by ring
        _ = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 := by
            rw [h1, h2', h3, h4]
        _ = 0 := hq0
    | ⟨1, _⟩, _, hz =>
      have h0 := hz 0 (by intro h; cases h)
      have h2' := hz 2 (by intro h; cases h)
      have h3 := hz 3 (by intro h; cases h)
      have h4 := hz 4 (by intro h; cases h)
      calc x 1 * x 1 = 0 * 0 + x 1 * x 1 + 0 * 0 + 0 * 0 + 0 * 0 := by ring
        _ = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 := by
            rw [h0, h2', h3, h4]
        _ = 0 := hq0
    | ⟨2, _⟩, _, hz =>
      have h0 := hz 0 (by intro h; cases h)
      have h1 := hz 1 (by intro h; cases h)
      have h3 := hz 3 (by intro h; cases h)
      have h4 := hz 4 (by intro h; cases h)
      calc x 2 * x 2 = 0 * 0 + 0 * 0 + x 2 * x 2 + 0 * 0 + 0 * 0 := by ring
        _ = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 := by
            rw [h0, h1, h3, h4]
        _ = 0 := hq0
    | ⟨3, _⟩, _, hz =>
      have h0 := hz 0 (by intro h; cases h)
      have h1 := hz 1 (by intro h; cases h)
      have h2' := hz 2 (by intro h; cases h)
      have h4 := hz 4 (by intro h; cases h)
      calc x 3 * x 3 = 0 * 0 + 0 * 0 + 0 * 0 + x 3 * x 3 + 0 * 0 := by ring
        _ = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 := by
            rw [h0, h1, h2', h4]
        _ = 0 := hq0
    | ⟨4, _⟩, _, hz =>
      have h0 := hz 0 (by intro h; cases h)
      have h1 := hz 1 (by intro h; cases h)
      have h2' := hz 2 (by intro h; cases h)
      have h3 := hz 3 (by intro h; cases h)
      calc x 4 * x 4 = 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + x 4 * x 4 := by ring
        _ = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 := by
            rw [h0, h1, h2', h3]
        _ = 0 := hq0
  exact hi0 (mul_self_eq_zero.mp hsq0)

private theorem sum5_two_nonzero {K : Type} [Field K] (i j : Fin 5) (hij : i ≠ j)
    (w : Fin 5 -> K) (hzero : ∀ k : Fin 5, k ≠ i -> k ≠ j -> w k = 0) :
    w 0 + w 1 + w 2 + w 3 + w 4 = w i + w j := by
  have hsum : ∀ (u : Fin 5 -> K),
      u 0 + u 1 + u 2 + u 3 + u 4 =
      (if i = 0 then u 0 else 0) + (if i = 1 then u 1 else 0) +
      (if i = 2 then u 2 else 0) + (if i = 3 then u 3 else 0) +
      (if i = 4 then u 4 else 0) +
      ((if j = 0 then u 0 else 0) + (if j = 1 then u 1 else 0) +
      (if j = 2 then u 2 else 0) + (if j = 3 then u 3 else 0) +
      (if j = 4 then u 4 else 0)) +
      ((if 0 ≠ i ∧ 0 ≠ j then u 0 else 0) + (if 1 ≠ i ∧ 1 ≠ j then u 1 else 0) +
      (if 2 ≠ i ∧ 2 ≠ j then u 2 else 0) + (if 3 ≠ i ∧ 3 ≠ j then u 3 else 0) +
      (if 4 ≠ i ∧ 4 ≠ j then u 4 else 0)) := by
    intro u
    have hsplit : ∀ k : Fin 5,
        u k = (if i = k then u k else 0) + (if j = k then u k else 0) +
          (if k ≠ i ∧ k ≠ j then u k else 0) := by
      intro k
      by_cases hki : i = k
      · have hkj : j ≠ k := fun h => hij (hki.trans h.symm)
        simp [hki, hkj]
      · by_cases hkj : j = k
        · simp [hki, hkj]
        · have hboth : k ≠ i ∧ k ≠ j := ⟨Ne.symm hki, Ne.symm hkj⟩
          simp [hki, hkj, hboth]
    have s0 := hsplit 0
    have s1 := hsplit 1
    have s2 := hsplit 2
    have s3 := hsplit 3
    have s4 := hsplit 4
    calc u 0 + u 1 + u 2 + u 3 + u 4
        = ((if i = 0 then u 0 else 0) + (if j = 0 then u 0 else 0) + (if 0 ≠ i ∧ 0 ≠ j then u 0 else 0)) +
          ((if i = 1 then u 1 else 0) + (if j = 1 then u 1 else 0) + (if 1 ≠ i ∧ 1 ≠ j then u 1 else 0)) +
          ((if i = 2 then u 2 else 0) + (if j = 2 then u 2 else 0) + (if 2 ≠ i ∧ 2 ≠ j then u 2 else 0)) +
          ((if i = 3 then u 3 else 0) + (if j = 3 then u 3 else 0) + (if 3 ≠ i ∧ 3 ≠ j then u 3 else 0)) +
          ((if i = 4 then u 4 else 0) + (if j = 4 then u 4 else 0) + (if 4 ≠ i ∧ 4 ≠ j then u 4 else 0)) := by
            rw [← s0, ← s1, ← s2, ← s3, ← s4]
      _ = _ := by ring
  have hpick : ∀ (t : Fin 5),
      (if t = 0 then w 0 else 0) + (if t = 1 then w 1 else 0) +
      (if t = 2 then w 2 else 0) + (if t = 3 then w 3 else 0) +
      (if t = 4 then w 4 else 0) = w t := by
    intro t
    match t with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
    | ⟨2, _⟩ => simp
    | ⟨3, _⟩ => simp
    | ⟨4, _⟩ => simp
  have hrem : ∀ k : Fin 5, (if k ≠ i ∧ k ≠ j then w k else 0) = 0 := by
    intro k
    by_cases hk : k ≠ i ∧ k ≠ j
    · simp [hk, hzero k hk.1 hk.2]
    · simp [hk]
  rw [hsum w, hpick i, hpick j, hrem 0, hrem 1, hrem 2, hrem 3, hrem 4]
  ring

private theorem smooth_implies_pairwiseDistinct (K : Type) [Field K] (lam : Vec5 K)
    (iota : K) (hiota : iota * iota = -1) (hsmooth : IsSmoothBaseLocus lam) :
    PairwiseDistinct lam := by
  intro i j hij hlam_eq
  let p : Vec5 K := fun k => if k = i then 1 else if k = j then iota else 0
  have hpi : p i = 1 := by simp [p]
  have hpj : p j = iota := by simp [p, hij.symm]
  have hp_other : ∀ k : Fin 5, k ≠ i -> k ≠ j -> p k = 0 := by
    intro k hki hkj
    simp [p, hki, hkj]
  have hq0 : quadric0 p = 0 := by
    dsimp [quadric0]
    have hsum := sum5_two_nonzero i j hij (fun k => p k * p k)
      (fun k hki hkj => by rw [hp_other k hki hkj]; ring)
    rw [hsum, hpi, hpj, one_mul, hiota]
    ring
  have hq1 : quadric1 lam p = 0 := by
    dsimp [quadric1]
    have hsum := sum5_two_nonzero i j hij (fun k => lam k * (p k * p k))
      (fun k hki hkj => by rw [hp_other k hki hkj]; ring)
    rw [hsum, hpi, hpj, hlam_eq, one_mul, hiota]
    ring
  have hOn : OnBaseLocus lam p := ⟨⟨i, by rw [hpi]; exact one_ne_zero⟩, hq0, hq1⟩
  rcases hsmooth p hOn with ⟨a, b, hab⟩
  apply hab
  dsimp [jacobianMinor]
  by_cases hai : a = i
  · by_cases hbi : b = i
    · rw [hai, hbi]; ring
    · by_cases hbj : b = j
      · rw [hai, hbj, hlam_eq]; ring
      · rw [hp_other b hbi hbj]; ring
  · by_cases haj : a = j
    · by_cases hbi : b = i
      · rw [haj, hbi, hlam_eq]; ring
      · by_cases hbj : b = j
        · rw [haj, hbj]; ring
        · rw [hp_other b hbi hbj]; ring
    · rw [hp_other a hai haj]; ring

/-! ### Part 4: Concrete smooth and singular witnesses -/

private theorem smoothLamQ_distinct : PairwiseDistinct smoothLamQ := by
  intro i j hij
  match i, j, hij with
  | ⟨0, _⟩, ⟨0, _⟩, h | ⟨1, _⟩, ⟨1, _⟩, h | ⟨2, _⟩, ⟨2, _⟩, h
  | ⟨3, _⟩, ⟨3, _⟩, h | ⟨4, _⟩, ⟨4, _⟩, h => exact False.elim (h rfl)
  | ⟨0, _⟩, ⟨1, _⟩, _ | ⟨0, _⟩, ⟨2, _⟩, _ | ⟨0, _⟩, ⟨3, _⟩, _ | ⟨0, _⟩, ⟨4, _⟩, _
  | ⟨1, _⟩, ⟨0, _⟩, _ | ⟨1, _⟩, ⟨2, _⟩, _ | ⟨1, _⟩, ⟨3, _⟩, _ | ⟨1, _⟩, ⟨4, _⟩, _
  | ⟨2, _⟩, ⟨0, _⟩, _ | ⟨2, _⟩, ⟨1, _⟩, _ | ⟨2, _⟩, ⟨3, _⟩, _ | ⟨2, _⟩, ⟨4, _⟩, _
  | ⟨3, _⟩, ⟨0, _⟩, _ | ⟨3, _⟩, ⟨1, _⟩, _ | ⟨3, _⟩, ⟨2, _⟩, _ | ⟨3, _⟩, ⟨4, _⟩, _
  | ⟨4, _⟩, ⟨0, _⟩, _ | ⟨4, _⟩, ⟨1, _⟩, _ | ⟨4, _⟩, ⟨2, _⟩, _ | ⟨4, _⟩, ⟨3, _⟩, _ =>
    dsimp [smoothLamQ]
    decide

theorem main_proof :
    (∀ (K : Type) [Field K] (lam : Vec5 K),
      HasFiveDistinctDiscRoots lam ↔ PairwiseDistinct lam) ∧
    (∀ (K : Type) [Field K] (lam : Vec5 K),
      (2 : K) ≠ 0 -> HasFiveDistinctDiscRoots lam -> IsSmoothBaseLocus lam) ∧
    (∀ (K : Type) [Field K] (lam : Vec5 K) (iota : K),
      (2 : K) ≠ 0 -> iota * iota = -1 ->
      (IsSmoothBaseLocus lam ↔ HasFiveDistinctDiscRoots lam) ∧
      (IsSmoothBaseLocus lam ↔ PairwiseDistinct lam)) ∧
    ((HasFiveDistinctDiscRoots smoothLamQ ∧ IsSmoothBaseLocus smoothLamQ) ∧
      (∀ (K : Type) [Field K] (iota : K),
        (2 : K) ≠ 0 -> iota * iota = -1 -> ¬ IsSmoothBaseLocus (singularLam K))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ lam
    exact hasFiveDistinctDiscRoots_iff_pairwiseDistinct K lam
  · intro K _ lam h2 hroots
    exact pairwiseDistinct_implies_smooth K lam h2
      ((hasFiveDistinctDiscRoots_iff_pairwiseDistinct K lam).mp hroots)
  · intro K _ lam iota h2 hiota
    have hiff_dist : IsSmoothBaseLocus lam ↔ PairwiseDistinct lam :=
      ⟨smooth_implies_pairwiseDistinct K lam iota hiota,
       pairwiseDistinct_implies_smooth K lam h2⟩
    exact ⟨hiff_dist.trans (hasFiveDistinctDiscRoots_iff_pairwiseDistinct K lam).symm, hiff_dist⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (hasFiveDistinctDiscRoots_iff_pairwiseDistinct Rat smoothLamQ).mpr smoothLamQ_distinct
    · exact pairwiseDistinct_implies_smooth Rat smoothLamQ (by decide) smoothLamQ_distinct
    · intro K _ iota _ hiota hsmooth
      have hdist := smooth_implies_pairwiseDistinct K (singularLam K) iota hiota hsmooth
      exact hdist 0 1 (by decide) rfl

end OMA.P_mo_181472

theorem OMA.solution : type_of% @OMA.S_mo_181472.main :=
  OMA.P_mo_181472.main_proof
