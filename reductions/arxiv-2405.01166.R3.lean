import OMAStatements.S_arxiv_2405_01166

-- Source: https://arxiv.org/abs/2410.07581, Chen, He and Wang, (3.4)
-- Statement: https://arxiv.org/abs/2405.01166, Wang, Conjecture 4.1
-- Credit: @DoyeonKim3604

open OMA.S_arxiv_2405_01166 Finset
namespace OMA.R_arxiv_2405_01166_R3

/-- The signed composition expansion (3.4), grouped by partition.
For a single part 1 only orderings beginning with 1 survive. Label the
remaining parts, distinguish part i of size g, and record the set T of
labels before it. The multiplicity at a prefix set T is |T|!(m-1-|T|)!.
The g-j occurrences of offset j correspond to u=j-1, u+v+w=g-2.
Summing over this same triangle for all three paths preserves all three
marginals. Divide out permutations of equal labels in the final sum. -/
def H1 : Prop :=
  let F (s : List ℕ) (t : ℕ) : ℚ :=
    ∑ r ∈ range s.length, ∑ j ∈ range (s[r]?.getD 0),
      if (s.take r).sum + j + 1 ≤ t then ((s[r]?.getD 0 - (j+1) : ℕ) : ℚ) else 0
  let W (a b c : ℕ) (s : List ℕ) : ℚ :=
    ∑ p ∈ s.permutations.toFinset, ((p.headD 0 : ℚ) / ((p.headD 0 : ℚ) - 1)) *
      (F p a + F p b + F p c - F p p.sum - F p 1)
  let C {m : ℕ} (d : Fin m → ℕ) (S : Finset (Fin m)) (t : ℤ) : ℕ :=
    ∑ T ∈ S.powerset, if (∑ i ∈ T, (d i : ℤ)) < t then
      T.card.factorial * (S.card - T.card).factorial else 0
  let B (a b c : ℕ) (s : List ℕ) : ℚ :=
    let d := s.get
    let tri (g : ℕ) := ((range g) ×ˢ (range g) ×ˢ (range g)).filter
      (fun r => r.1 + r.2.1 + r.2.2 + 2 = g)
    let denom : ℕ := ∏ g ∈ s.toFinset, (s.count g).factorial
    (∑ i : Fin s.length, ∑ r ∈ tri (d i),
      let S := univ.erase i
      ((C d S (a - 1 - (r.1 : ℤ)) + C d S (b - 1 - (r.2.1 : ℤ)) +
        C d S (c - 1 - (r.2.2 : ℤ)) : ℕ) : ℚ) - s.length.factorial) / denom
  let coef (a b c : ℕ) {n : ℕ} (l : Nat.Partition n) : ℚ :=
    let s := (l.parts.erase 1).toList
    let p : ℕ := (s.map (fun i => i - 1)).prod
    (p : ℚ) * (if 1 ∈ l.parts then B a b c s else W a b c s)
  ∀ a b c : ℕ, b ≤ a → c ≤ b → 2 ≤ b → 1 ≤ c →
    chromSymm (theta a b c) (a + b + c - 1) =
      ∑ l : Nat.Partition (a + b + c - 1), coef a b c l • eProd (a + b + c - 1) l

/-- The remaining arithmetic inequality, with no part equal to one. -/
def H2 : Prop :=
  let F (s : List ℕ) (t : ℕ) : ℚ :=
    ∑ r ∈ range s.length, ∑ j ∈ range (s[r]?.getD 0),
      if (s.take r).sum + j + 1 ≤ t then ((s[r]?.getD 0 - (j+1) : ℕ) : ℚ) else 0
  let W (a b c : ℕ) (s : List ℕ) : ℚ :=
    ∑ p ∈ s.permutations.toFinset, ((p.headD 0 : ℚ) / ((p.headD 0 : ℚ) - 1)) *
      (F p a + F p b + F p c - F p p.sum - F p 1)
  ∀ a b c : ℕ, b ≤ a → c ≤ b → 2 ≤ b → 1 ≤ c →
    ∀ s : List ℕ, s.sum = a + b + c - 1 → (∀ i ∈ s, 2 ≤ i) → 0 ≤ W a b c s

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2405_01166.main := by
  classical
  intro hformula hordinary
  let C {m : ℕ} (d : Fin m → ℕ) (S : Finset (Fin m)) (t : ℤ) : ℕ :=
    ∑ T ∈ S.powerset, if (∑ i ∈ T, (d i : ℤ)) < t then
      T.card.factorial * (S.card - T.card).factorial else 0
  let B (a b c : ℕ) (s : List ℕ) : ℚ :=
    let d := s.get
    let tri (g : ℕ) := ((range g) ×ˢ (range g) ×ˢ (range g)).filter
      (fun r => r.1 + r.2.1 + r.2.2 + 2 = g)
    let denom : ℕ := ∏ g ∈ s.toFinset, (s.count g).factorial
    (∑ i : Fin s.length, ∑ r ∈ tri (d i),
      let S := univ.erase i
      ((C d S (a - 1 - (r.1 : ℤ)) + C d S (b - 1 - (r.2.1 : ℤ)) +
        C d S (c - 1 - (r.2.2 : ℤ)) : ℕ) : ℚ) - s.length.factorial) / denom
  have first {m : ℕ} (d : Fin m → ℕ) (S : Finset (Fin m)) (t : ℤ) (ht : 0 < t) :
      S.card.factorial + ∑ i ∈ S, C d (S.erase i) (t - d i) = C d S t := by
    let H (T : Finset (Fin m)) := if (∑ i ∈ T, (d i : ℤ)) < t then
      (T.card - 1).factorial * (S.card - T.card).factorial else 0
    have eq : ∑ i ∈ S, C d (S.erase i) (t - d i) = ∑ T ∈ S.powerset, ∑ _i ∈ T, H T := by
      unfold C
      rw [sum_sigma', sum_sigma']
      refine sum_nbij' (fun p => ⟨insert p.1 p.2, p.1⟩) (fun p => ⟨p.2, p.1.erase p.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨i,T⟩ h
        simp only [mem_sigma, mem_powerset, subset_erase] at h
        exact mem_sigma.mpr ⟨mem_powerset.mpr (insert_subset h.1 h.2.1), mem_insert_self ..⟩
      · rintro ⟨T,i⟩ h
        simp only [mem_sigma, mem_powerset] at h
        exact mem_sigma.mpr ⟨h.1 h.2, mem_powerset.mpr (erase_subset_erase _ h.1)⟩
      · rintro ⟨i,T⟩ h
        simp only [mem_sigma, mem_powerset, subset_erase] at h
        dsimp
        rw [erase_insert h.2.2]
      · rintro ⟨T,i⟩ h
        simp only [mem_sigma, mem_powerset] at h
        dsimp
        rw [insert_erase h.2]
      · rintro ⟨i,T⟩ h
        simp only [mem_sigma, mem_powerset, subset_erase] at h
        dsimp [H]
        rw [sum_insert h.2.2, card_erase_of_mem h.1, card_insert_of_notMem h.2.2,
          Nat.add_sub_cancel, show S.card - 1 - T.card = S.card - (T.card + 1) by omega]
        split_ifs <;> first | rfl | omega
    rw [eq, show S.card.factorial = ∑ T ∈ S.powerset, if T = ∅ then S.card.factorial else 0 by simp,
      ← sum_add_distrib]
    unfold C
    refine sum_congr rfl fun T hT => ?_
    by_cases h : T = ∅
    · subst T
      simp [ht]
    · have hpos : 0 < T.card := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
      have hf : T.card.factorial = T.card * (T.card - 1).factorial := by
        simpa [Nat.sub_add_cancel hpos] using Nat.factorial_succ (T.card - 1)
      simp only [if_neg h, zero_add, sum_const, smul_eq_mul, H, hf]
      split <;> simp [mul_assoc]
  have last {m : ℕ} (d : Fin m → ℕ) (S : Finset (Fin m)) (t : ℤ) :
      ∑ i ∈ S, C d (S.erase i) t ≤ C d S t := by
    let H (T : Finset (Fin m)) := if (∑ i ∈ T, (d i : ℤ)) < t then
      T.card.factorial * (S.card - T.card - 1).factorial else 0
    have eq : ∑ i ∈ S, C d (S.erase i) t = ∑ T ∈ S.powerset, ∑ _i ∈ S \ T, H T := by
      unfold C
      rw [sum_sigma', sum_sigma']
      refine sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_
        (fun _ _ => rfl) (fun _ _ => rfl) ?_
      · rintro ⟨i,T⟩ h
        simp only [mem_sigma, mem_powerset, subset_erase] at h
        exact mem_sigma.mpr ⟨mem_powerset.mpr h.2.1, mem_sdiff.mpr ⟨h.1,h.2.2⟩⟩
      · rintro ⟨T,i⟩ h
        simp only [mem_sigma, mem_powerset, mem_sdiff] at h
        exact mem_sigma.mpr ⟨h.2.1, mem_powerset.mpr (subset_erase.mpr ⟨h.1,h.2.2⟩)⟩
      · rintro ⟨i,T⟩ h
        simp only [mem_sigma] at h
        dsimp [H]
        rw [card_erase_of_mem h.1, show S.card - 1 - T.card = S.card - T.card - 1 by omega]
    rw [eq]
    unfold C
    refine sum_le_sum fun T hT => ?_
    rw [sum_const, smul_eq_mul, card_sdiff_of_subset (mem_powerset.mp hT)]
    dsimp [H]
    split
    · by_cases h : 0 < S.card - T.card
      · have hf : (S.card - T.card).factorial = (S.card - T.card) * (S.card - T.card - 1).factorial := by
          simpa [Nat.sub_add_cancel h] using Nat.factorial_succ (S.card - T.card - 1)
        rw [hf]
        exact le_of_eq (by ac_rfl)
      · simp [show S.card - T.card = 0 by omega]
    · simp
  have triple {m : ℕ} (d : Fin m → ℕ) (S : Finset (Fin m)) (x y z : ℤ)
      (hs : (∑ i ∈ S, (d i : ℤ)) < x + y + z) :
      (S.card + 1).factorial ≤ C d S x + C d S y + C d S z := by
    induction S using Finset.strongInductionOn generalizing x y z with
    | _ S ih =>
      have step (u v w : ℤ) (hu : 0 < u) (hsum : (∑ i ∈ S, (d i : ℤ)) < u + v + w) :
          (S.card + 1).factorial ≤ C d S u + C d S v + C d S w := by
        have h : ∑ _i ∈ S, S.card.factorial ≤
            ∑ i ∈ S, (C d (S.erase i) (u - d i) + C d (S.erase i) v + C d (S.erase i) w) := by
          refine sum_le_sum fun i hi => ?_
          have he : (S.erase i).card + 1 = S.card := by
            rw [card_erase_of_mem hi, Nat.sub_add_cancel (card_pos.mpr ⟨i, hi⟩)]
          have hh := ih (S.erase i) (erase_ssubset hi) (u - d i) v w (by
            rw [sum_erase_eq_sub hi]; omega)
          rwa [he] at hh
        rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib] at h
        rw [Nat.factorial_succ, add_mul, one_mul]
        have h1 := first d S u hu
        have h2 := last d S v
        have h3 := last d S w
        omega
      have hn : 0 ≤ ∑ i ∈ S, (d i : ℤ) := sum_nonneg (fun _ _ => by positivity)
      by_cases hx : 0 < x
      · exact step x y z hx hs
      by_cases hy : 0 < y
      · have hh := step y x z hy (by omega)
        omega
      · have hh := step z x y (by omega) (by omega)
        omega
  have hB (a b c : ℕ) (s : List ℕ) (hs : s.sum + 2 = a + b + c) :
      0 ≤ B a b c s := by
    unfold B
    dsimp only
    refine div_nonneg (sum_nonneg fun i _ => sum_nonneg fun r hr => ?_) (by positivity)
    have ht := (mem_filter.mp hr).2
    have hd : ∑ j : Fin s.length, (s.get j : ℤ) = s.sum := by
      rw [← Nat.cast_sum, ← List.sum_ofFn, List.ofFn_get]
    apply sub_nonneg.mpr
    have h := triple s.get (univ.erase i) (a - 1 - (r.1 : ℤ))
      (b - 1 - (r.2.1 : ℤ)) (c - 1 - (r.2.2 : ℤ)) (by
        rw [sum_erase_eq_sub (mem_univ i), hd]; omega)
    have hi : (univ.erase i).card + 1 = s.length := by
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      have ip := i.isLt
      omega
    rw [hi] at h
    exact_mod_cast h
  intro a b c hba hcb hb hc
  refine ⟨_, ?_, hformula a b c hba hcb hb hc⟩
  intro l
  dsimp only
  refine mul_nonneg (by positivity) ?_
  by_cases h : 1 ∈ l.parts
  · rw [if_pos h]
    apply hB
    rw [Multiset.sum_toList]
    have hparts := Multiset.sum_erase h
    rw [l.parts_sum] at hparts
    omega
  · rw [if_neg h, Multiset.erase_of_notMem h]
    refine hordinary a b c hba hcb hb hc _ (by rw [Multiset.sum_toList, l.parts_sum]) ?_
    intro i hi
    have hm := Multiset.mem_toList.mp hi
    have hp := l.parts_pos hm
    have hn : i ≠ 1 := by rintro rfl; contradiction
    omega

end OMA.R_arxiv_2405_01166_R3
