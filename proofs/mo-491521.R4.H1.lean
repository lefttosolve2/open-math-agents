import OMAReductions.R_mo_491521_R4

namespace MO491521Core

open OMA.S_mo_491521 (jumps volume)
open scoped Classical

private def flipBit (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

private lemma flipBit_zero : flipBit 0 = 1 := rfl
private lemma flipBit_one : flipBit 1 = 0 := rfl

private lemma flipBit_invol (a : Fin 2) : flipBit (flipBit a) = a := by
  fin_cases a <;> rfl

private lemma flipBit_eq_iff (a b : Fin 2) : flipBit a = flipBit b ↔ a = b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma jumps_flip {n : ℕ} (x : Fin n → Fin 2) :
    jumps (fun i => flipBit (x i)) = jumps x := by
  unfold jumps
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, flipBit_eq_iff]

private lemma jumps_update_le_of_adj_eq {n : ℕ} (u : Fin n → Fin 2) (q p : Fin n)
    (huq : u q = 0) (hup : u p = 1) (hadj : p.val + 1 = q.val ∨ q.val + 1 = p.val) :
    jumps (Function.update u q 1) ≤ jumps u := by
  let u' := Function.update u q 1
  let P (v : Fin n → Fin 2) (i : Fin n) : Prop :=
    ∃ j : Fin n, j.val = i.val + 1 ∧ v i ≠ v j
  let S := Finset.univ.filter (P u)
  let S' := Finset.univ.filter (P u')
  change S'.card ≤ S.card
  -- Identify the edge e0 between p and q (dropped from S) and the other possible edge e1 (added to S')
  have hdrop : ∃ e0 : Fin n, e0 ∈ S ∧ e0 ∉ S' ∧ (e0 = q ∨ e0.val + 1 = q.val) := by
    rcases hadj with hpq | hqp
    · refine ⟨p, ?_, ?_, Or.inr hpq⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, q, hpq.symm, ?_⟩
        rw [hup, huq]; decide
      · intro hmem
        obtain ⟨j, hj, hne⟩ := (Finset.mem_filter.mp hmem).2
        have hjq : j = q := Fin.ext (by omega)
        rw [hjq] at hne
        have hpq_ne : p ≠ q := fun h => by subst h; omega
        simp [u', hpq_ne, hup] at hne
    · refine ⟨q, ?_, ?_, Or.inl rfl⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, p, hqp.symm, ?_⟩
        rw [huq, hup]; decide
      · intro hmem
        obtain ⟨j, hj, hne⟩ := (Finset.mem_filter.mp hmem).2
        have hjp : j = p := Fin.ext (by omega)
        rw [hjp] at hne
        have hpq_ne : p ≠ q := fun h => by subst h; omega
        simp [u', hpq_ne, hup] at hne
  obtain ⟨e0, he0S, he0nS', he0_case⟩ := hdrop
  have hother : ∀ i ∈ S' \ S, i ≠ e0 ∧ (i = q ∨ i.val + 1 = q.val) := by
    intro i hi
    obtain ⟨hiS', hinS⟩ := Finset.mem_sdiff.mp hi
    refine ⟨fun h => he0nS' (h ▸ hiS'), ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨hiq, hiq1⟩ := hnot
    obtain ⟨j, hj, hne⟩ := (Finset.mem_filter.mp hiS').2
    have hjq : j ≠ q := fun h => hiq1 (by rw [← h, hj])
    have hu'i : u' i = u i := Function.update_of_ne hiq 1 u
    have hu'j : u' j = u j := Function.update_of_ne hjq 1 u
    rw [hu'i, hu'j] at hne
    exact hinS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, hj, hne⟩)
  have hsdiff_card : (S' \ S).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨ha0, hac⟩ := hother a ha
    obtain ⟨hb0, hbc⟩ := hother b hb
    rcases he0_case with he0q | he0q
    · rw [he0q] at ha0 hb0
      have ha1 : a.val + 1 = q.val := hac.resolve_left ha0
      have hb1 : b.val + 1 = q.val := hbc.resolve_left hb0
      exact Fin.ext (by omega)
    · have ha1 : a = q := hac.resolve_right (fun h => ha0 (Fin.ext (by omega)))
      have hb1 : b = q := hbc.resolve_right (fun h => hb0 (Fin.ext (by omega)))
      exact ha1.trans hb1.symm
  have h1 : S'.card = (S' \ S).card + (S' ∩ S).card := (Finset.card_sdiff_add_card_inter S' S).symm
  have h2 : (S' ∩ S).card + 1 ≤ S.card := by
    have hsub : insert e0 (S' ∩ S) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact he0S
      · exact (Finset.mem_inter.mp hx').2
    have hnot : e0 ∉ S' ∩ S := fun h => he0nS' (Finset.mem_inter.mp h).1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hle
    exact hle
  omega

-- Prefix-height symmetric-chain operators on Fin r → Fin 2

private def zeros {r : ℕ} (b : Fin r → Fin 2) : ℕ :=
  (Finset.univ.filter (fun i : Fin r => b i = 0)).card

private def height {r : ℕ} (b : Fin r → Fin 2) (s : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < s), if b i = 0 then (1 : ℤ) else -1

private lemma height_zero {r : ℕ} (b : Fin r → Fin 2) : height b 0 = 0 := by
  simp [height]

private lemma height_succ {r : ℕ} (b : Fin r → Fin 2) {s : ℕ} (hs : s < r) :
    height b (s + 1) = height b s + if b ⟨s, hs⟩ = 0 then 1 else -1 := by
  unfold height
  have hsplit : Finset.univ.filter (fun i : Fin r => i.val < s + 1) =
      insert ⟨s, hs⟩ (Finset.univ.filter (fun i : Fin r => i.val < s)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨s, hs⟩ : Fin r) ∉ Finset.univ.filter (fun i : Fin r => i.val < s) := by
    simp
  rw [hsplit, Finset.sum_insert hnot, add_comm]

private lemma height_full {r : ℕ} (b : Fin r → Fin 2) :
    height b r = 2 * (zeros b : ℤ) - (r : ℤ) := by
  unfold height zeros
  have hall : Finset.univ.filter (fun i : Fin r => i.val < r) = Finset.univ := by
    ext i; simp [i.isLt]
  rw [hall]
  have hsum : (∑ i : Fin r, if b i = 0 then (1 : ℤ) else -1) + (r : ℤ) =
      ∑ i : Fin r, if b i = 0 then (2 : ℤ) else 0 := by
    have hr : (r : ℤ) = ∑ _i : Fin r, (1 : ℤ) := by simp
    rw [hr, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hsum2 : (∑ i : Fin r, if b i = 0 then (2 : ℤ) else 0) =
      2 * ((Finset.univ.filter (fun i : Fin r => b i = 0)).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

private def minH {r : ℕ} (b : Fin r → Fin 2) : ℤ :=
  (Finset.range (r + 1)).inf' (by simp) (height b)

private lemma minH_le {r : ℕ} (b : Fin r → Fin 2) {s : ℕ} (hs : s ≤ r) :
    minH b ≤ height b s :=
  Finset.inf'_le (height b) (Finset.mem_range.mpr (by omega))

private lemma minH_le_zero {r : ℕ} (b : Fin r → Fin 2) : minH b ≤ 0 := by
  simpa [height_zero] using minH_le b (Nat.zero_le r)

private lemma exists_minH {r : ℕ} (b : Fin r → Fin 2) :
    ∃ s ∈ Finset.range (r + 1), height b s = minH b := by
  have hne : (Finset.range (r + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩
  obtain ⟨s, hs, h⟩ := Finset.exists_mem_eq_inf' hne (height b)
  exact ⟨s, hs, h.symm⟩

private def minSet {r : ℕ} (b : Fin r → Fin 2) : Finset ℕ :=
  (Finset.range (r + 1)).filter (fun s => height b s = minH b)

private lemma minSet_nonempty {r : ℕ} (b : Fin r → Fin 2) : (minSet b).Nonempty := by
  obtain ⟨s, hs, heq⟩ := exists_minH b
  exact ⟨s, Finset.mem_filter.mpr ⟨hs, heq⟩⟩

private def lastMinIdx {r : ℕ} (b : Fin r → Fin 2) : ℕ :=
  (minSet b).max' (minSet_nonempty b)

private def firstMinIdx {r : ℕ} (b : Fin r → Fin 2) : ℕ :=
  (minSet b).min' (minSet_nonempty b)

private lemma lastMinIdx_spec {r : ℕ} (b : Fin r → Fin 2) :
    lastMinIdx b ≤ r ∧ height b (lastMinIdx b) = minH b ∧
      ∀ s : ℕ, lastMinIdx b < s → s ≤ r → minH b + 1 ≤ height b s := by
  have hmem := Finset.max'_mem (minSet b) (minSet_nonempty b)
  obtain ⟨hr, heq⟩ := Finset.mem_filter.mp hmem
  change lastMinIdx b ∈ Finset.range (r + 1) at hr
  refine ⟨by rw [Finset.mem_range] at hr; omega, heq, ?_⟩
  intro s hlt hsr
  have hge := minH_le b hsr
  have hne : height b s ≠ minH b := by
    intro h
    have hs_mem : s ∈ minSet b := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
    have hle := Finset.le_max' (minSet b) s hs_mem
    change s ≤ lastMinIdx b at hle
    omega
  omega

private lemma lastMinIdx_lt {r : ℕ} (b : Fin r → Fin 2) (h : minH b < height b r) :
    lastMinIdx b < r := by
  obtain ⟨hle, heq, _⟩ := lastMinIdx_spec b
  by_contra hge
  have : lastMinIdx b = r := by omega
  rw [this] at heq
  omega

private lemma lastMinIdx_bit_zero {r : ℕ} (b : Fin r → Fin 2) (h : minH b < height b r) :
    b ⟨lastMinIdx b, lastMinIdx_lt b h⟩ = 0 := by
  have hlt := lastMinIdx_lt b h
  obtain ⟨_, heq, hgt⟩ := lastMinIdx_spec b
  have hnext := hgt (lastMinIdx b + 1) (by omega) (by omega)
  rw [height_succ b hlt, heq] at hnext
  rcases fin2_eq_zero_or_one (b ⟨lastMinIdx b, hlt⟩) with h0 | h1
  · exact h0
  · rw [h1] at hnext; norm_num at hnext

private lemma lastMinIdx_prev_bit_one {r : ℕ} (b : Fin r → Fin 2) (h : minH b < height b r)
    (hpos : 0 < lastMinIdx b) :
    b ⟨lastMinIdx b - 1, by have := lastMinIdx_lt b h; omega⟩ = 1 := by
  have hlt := lastMinIdx_lt b h
  obtain ⟨_, heq, _⟩ := lastMinIdx_spec b
  have hprev_le : minH b ≤ height b (lastMinIdx b - 1) := minH_le b (by omega)
  have hs : (lastMinIdx b - 1) + 1 = lastMinIdx b := by omega
  have hstep := height_succ b (s := lastMinIdx b - 1) (by omega)
  rw [hs, heq] at hstep
  rcases fin2_eq_zero_or_one (b ⟨lastMinIdx b - 1, by omega⟩) with h0 | h1
  · rw [h0] at hstep; simp at hstep; omega
  · exact h1

private def stepDown {r : ℕ} (b : Fin r → Fin 2) : Fin r → Fin 2 :=
  if h : minH b < height b r then Function.update b ⟨lastMinIdx b, lastMinIdx_lt b h⟩ 1 else b

private def stepUp {r : ℕ} (b : Fin r → Fin 2) : Fin r → Fin 2 :=
  if h : 0 < firstMinIdx b ∧ firstMinIdx b ≤ r then
    Function.update b ⟨firstMinIdx b - 1, by omega⟩ 0
  else b

private lemma height_update_zero_to_one {r : ℕ} (b : Fin r → Fin 2) (i : Fin r) (hi : b i = 0)
    (s : ℕ) :
    height (Function.update b i 1) s =
      if s ≤ i.val then height b s else height b s - 2 := by
  unfold height
  set T := Finset.univ.filter (fun j : Fin r => j.val < s)
  by_cases hsi : s ≤ i.val
  · rw [if_pos hsi]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := fun h => by
      have := (Finset.mem_filter.mp hj).2
      subst h; omega
    rw [Function.update_of_ne hji]
  · rw [if_neg hsi]
    have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
    rw [← Finset.add_sum_erase _ _ hiT, ← Finset.add_sum_erase _ _ hiT]
    have hrest : ∑ j ∈ T.erase i, (if Function.update b i 1 j = 0 then (1 : ℤ) else -1) =
        ∑ j ∈ T.erase i, (if b j = 0 then (1 : ℤ) else -1) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, Function.update_self, hi]
    norm_num
    ring

private lemma stepDown_props {r : ℕ} (b : Fin r → Fin 2) (h : minH b < height b r) :
    height (stepDown b) r = height b r - 2 ∧
    minH (stepDown b) = minH b - 1 ∧
    firstMinIdx (stepDown b) = lastMinIdx b + 1 ∧
    stepUp (stepDown b) = b ∧
    zeros (stepDown b) + 1 = zeros b := by
  have hlt := lastMinIdx_lt b h
  let i : Fin r := ⟨lastMinIdx b, hlt⟩
  have hbi : b i = 0 := lastMinIdx_bit_zero b h
  have hsd : stepDown b = Function.update b i 1 := by simp [stepDown, h, i]
  have hh : ∀ s : ℕ, height (stepDown b) s = if s ≤ i.val then height b s else height b s - 2 := by
    intro s
    rw [hsd]
    exact height_update_zero_to_one b i hbi s
  obtain ⟨_, heq, hgt⟩ := lastMinIdx_spec b
  have hhr : height (stepDown b) r = height b r - 2 := by
    rw [hh r, if_neg (by show ¬ r ≤ lastMinIdx b; omega)]
  have hge_min : ∀ s ≤ r, minH b - 1 ≤ height (stepDown b) s := by
    intro s hsr
    rw [hh s]
    by_cases hsi : s ≤ i.val
    · rw [if_pos hsi]; have := minH_le b hsr; omega
    · rw [if_neg hsi]
      have hgt_s : lastMinIdx b < s := by dsimp [i] at hsi; omega
      have := hgt s hgt_s hsr
      omega
  have hat_next : height (stepDown b) (lastMinIdx b + 1) = minH b - 1 := by
    rw [hh (lastMinIdx b + 1), if_neg (by show ¬ lastMinIdx b + 1 ≤ lastMinIdx b; omega),
      height_succ b hlt, heq, show b ⟨lastMinIdx b, hlt⟩ = 0 from hbi]
    simp only [if_true]
    omega
  have hmin_eq : minH (stepDown b) = minH b - 1 := by
    apply le_antisymm
    · rw [← hat_next]; exact minH_le (stepDown b) (by omega)
    · obtain ⟨s, hs, hse⟩ := exists_minH (stepDown b)
      rw [← hse]
      exact hge_min s (by rw [Finset.mem_range] at hs; omega)
  have hfirst_eq : firstMinIdx (stepDown b) = lastMinIdx b + 1 := by
    apply le_antisymm
    · apply Finset.min'_le
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hat_next.trans hmin_eq.symm⟩
    · have hmem := Finset.min'_mem (minSet (stepDown b)) (minSet_nonempty (stepDown b))
      obtain ⟨hsr, hseq⟩ := Finset.mem_filter.mp hmem
      set s := firstMinIdx (stepDown b)
      change s ∈ Finset.range (r + 1) at hsr
      change height (stepDown b) s = minH (stepDown b) at hseq
      by_contra hlt_s
      have hsi : s ≤ i.val := by dsimp [i]; omega
      rw [hh s, if_pos hsi, hmin_eq] at hseq
      have hle_min : minH b ≤ height b s :=
        minH_le b (s := s) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hsr))
      omega
  have hup : stepUp (stepDown b) = b := by
    unfold stepUp
    have hcond : 0 < firstMinIdx (stepDown b) ∧ firstMinIdx (stepDown b) ≤ r := by
      rw [hfirst_eq]; omega
    have hidx : (⟨firstMinIdx (stepDown b) - 1, by omega⟩ : Fin r) = i :=
      Fin.ext (by simp [hfirst_eq, i])
    rw [dif_pos hcond, hidx, hsd]
    funext j
    by_cases hji : j = i
    · subst hji; simp [hbi]
    · simp [hji]
  have hzeros : zeros (stepDown b) + 1 = zeros b := by
    have h1 := height_full b
    have h2 := height_full (stepDown b)
    omega
  exact ⟨hhr, hmin_eq, hfirst_eq, hup, hzeros⟩

-- Oriented free-coordinate ordering L = L_left ++ L_right around a pin p0 ∈ M

private def orientedFree {n : ℕ} (M : Finset (Fin n)) (p0 : Fin n) : List (Fin n) :=
  ((Finset.univ.filter (fun i : Fin n => i ∉ M ∧ i < p0)).sort (· ≥ ·)) ++
  ((Finset.univ.filter (fun i : Fin n => i ∉ M ∧ p0 < i)).sort (· ≤ ·))

private lemma orientedFree_nodup {n : ℕ} (M : Finset (Fin n)) (p0 : Fin n) :
    (orientedFree M p0).Nodup := by
  unfold orientedFree
  rw [List.nodup_append]
  refine ⟨Finset.sort_nodup .., Finset.sort_nodup .., ?_⟩
  intro a ha b hb hab
  subst hab
  rw [Finset.mem_sort, Finset.mem_filter] at ha hb
  exact lt_asymm ha.2.2 hb.2.2

private lemma mem_orientedFree_iff {n : ℕ} {M : Finset (Fin n)} {p0 : Fin n} (hp0 : p0 ∈ M)
    (q : Fin n) : q ∈ orientedFree M p0 ↔ q ∉ M := by
  unfold orientedFree
  rw [List.mem_append, Finset.mem_sort, Finset.mem_sort, Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro (⟨_, h, _⟩ | ⟨_, h, _⟩) <;> exact h
  · intro hq
    have hne : q ≠ p0 := fun h => hq (h ▸ hp0)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨Finset.mem_univ q, hq, hlt⟩
    · exact Or.inr ⟨Finset.mem_univ q, hq, hgt⟩

private lemma orientedFree_length {n : ℕ} {M : Finset (Fin n)} {p0 : Fin n} (hp0 : p0 ∈ M) :
    (orientedFree M p0).length = (Finset.univ.filter (fun q : Fin n => q ∉ M)).card := by
  have hnd := orientedFree_nodup M p0
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext q
  simp [mem_orientedFree_iff hp0]

private lemma orientedFree_pred {n : ℕ} {M : Finset (Fin n)} {p0 : Fin n} (hp0 : p0 ∈ M)
    (k : ℕ) (hk : k < (orientedFree M p0).length) :
    let q := (orientedFree M p0)[k]
    ∃ p : Fin n, (p.val + 1 = q.val ∨ q.val + 1 = p.val) ∧
      (p ∈ M ∨ ∃ hk0 : 0 < k, (orientedFree M p0)[k - 1]'(by omega) = p) := by
  let L_left := (Finset.univ.filter (fun i : Fin n => i ∉ M ∧ i < p0)).sort (· ≥ ·)
  let L_right := (Finset.univ.filter (fun i : Fin n => i ∉ M ∧ p0 < i)).sort (· ≤ ·)
  have hLdef : orientedFree M p0 = L_left ++ L_right := rfl
  have hleft_pw : L_left.Pairwise (· ≥ ·) := Finset.pairwise_sort _ _
  have hleft_nd : L_left.Nodup := Finset.sort_nodup ..
  have hright_pw : L_right.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hright_nd : L_right.Nodup := Finset.sort_nodup ..
  by_cases hkl : k < L_left.length
  · have hq_eq : (orientedFree M p0)[k] = L_left[k] := by
      simp only [hLdef, List.getElem_append_left hkl]
    set q := L_left[k]
    have hq_mem : q ∈ L_left := List.getElem_mem hkl
    have hq_lt : q < p0 := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hq_mem)).2.2
    let p : Fin n := ⟨q.val + 1, by have := p0.isLt; omega⟩
    refine ⟨p, Or.inr (by rw [hq_eq]), ?_⟩
    by_cases hpM : p ∈ M
    · exact Or.inl hpM
    · right
      have hp_lt : p < p0 := by
        have hne : p ≠ p0 := fun h => hpM (h ▸ hp0)
        have hle : p.val ≤ p0.val := by show q.val + 1 ≤ p0.val; exact hq_lt
        exact lt_of_le_of_ne (Fin.le_def.mpr hle) hne
      have hp_mem : p ∈ L_left :=
        (Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpM, hp_lt⟩)
      obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem hp_mem
      have hjk : j < k := by
        by_contra hge
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hkj
        · have : p.val = q.val := congrArg Fin.val hjp.symm
          show False; dsimp [p] at this; omega
        · have hge' : q ≥ p := hjp ▸ List.pairwise_iff_getElem.mp hleft_pw k j hkl hj hkj
          have : p.val ≤ q.val := hge'
          dsimp [p] at this; omega
      refine ⟨by omega, ?_⟩
      have hkm1 : k - 1 < L_left.length := by omega
      have hget : (orientedFree M p0)[k - 1]'(by omega) = L_left[k - 1] := by
        simp only [hLdef, List.getElem_append_left hkm1]
      rw [hget]
      have hgt_q : q < L_left[k - 1] := by
        have hge1 : L_left[k - 1] ≥ q := List.pairwise_iff_getElem.mp hleft_pw (k - 1) k hkm1 hkl (by omega)
        have hne1 : L_left[k - 1] ≠ q := fun h => by
          have := (List.Nodup.getElem_inj_iff hleft_nd).mp h
          omega
        exact lt_of_le_of_ne hge1 hne1.symm
      have hle_p : L_left[k - 1] ≤ p := by
        rcases eq_or_lt_of_le (show j ≤ k - 1 by omega) with rfl | hjk1
        · exact hjp.le
        · exact hjp ▸ List.pairwise_iff_getElem.mp hleft_pw j (k - 1) hj hkm1 hjk1
      exact Fin.ext (by
        have h1 : q.val < (L_left[k - 1]).val := hgt_q
        have h2 : (L_left[k - 1]).val ≤ q.val + 1 := hle_p
        show (L_left[k - 1]).val = q.val + 1
        omega)
  · have hkr : k - L_left.length < L_right.length := by
      rw [hLdef, List.length_append] at hk; omega
    have hq_eq : (orientedFree M p0)[k] = L_right[k - L_left.length] := by
      simp only [hLdef, List.getElem_append_right (Nat.le_of_not_lt hkl)]
    set k' := k - L_left.length
    set q := L_right[k']
    have hq_mem : q ∈ L_right := List.getElem_mem hkr
    have hq_gt : p0 < q := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hq_mem)).2.2
    let p : Fin n := ⟨q.val - 1, by have := q.isLt; omega⟩
    refine ⟨p, Or.inl (by rw [hq_eq]; show q.val - 1 + 1 = q.val; have : p0.val < q.val := hq_gt; omega), ?_⟩
    by_cases hpM : p ∈ M
    · exact Or.inl hpM
    · right
      have hp_gt : p0 < p := by
        have hne : p ≠ p0 := fun h => hpM (h ▸ hp0)
        have hle : p0.val ≤ p.val := by show p0.val ≤ q.val - 1; have : p0.val < q.val := hq_gt; omega
        exact lt_of_le_of_ne (Fin.le_def.mpr hle) hne.symm
      have hp_mem : p ∈ L_right :=
        (Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpM, hp_gt⟩)
      obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem hp_mem
      have hjk : j < k' := by
        by_contra hge
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hkj
        · have : p.val = q.val := congrArg Fin.val hjp.symm
          have : p0.val < q.val := hq_gt
          dsimp [p] at *; omega
        · have hle' : q ≤ p := hjp ▸ List.pairwise_iff_getElem.mp hright_pw k' j hkr hj hkj
          have : q.val ≤ p.val := hle'
          have : p0.val < q.val := hq_gt
          dsimp [p] at *; omega
      refine ⟨by omega, ?_⟩
      have hkm1_ge : L_left.length ≤ k - 1 := by omega
      have hget : (orientedFree M p0)[k - 1]'(by omega) = L_right[k' - 1]'(by omega) := by
        have hsub : k - 1 - L_left.length = k' - 1 := by omega
        simp only [hLdef, List.getElem_append_right hkm1_ge, hsub]
      rw [hget]
      have hlt_q : L_right[k' - 1] < q := by
        have hle1 : L_right[k' - 1] ≤ q := List.pairwise_iff_getElem.mp hright_pw (k' - 1) k' (by omega) hkr (by omega)
        have hne1 : L_right[k' - 1] ≠ q := fun h => by
          have := (List.Nodup.getElem_inj_iff hright_nd).mp h
          omega
        exact lt_of_le_of_ne hle1 hne1
      have hge_p : p ≤ L_right[k' - 1] := by
        rcases eq_or_lt_of_le (show j ≤ k' - 1 by omega) with rfl | hjk1
        · exact hjp.symm.le
        · exact hjp ▸ List.pairwise_iff_getElem.mp hright_pw j (k' - 1) hj (by omega) hjk1
      exact Fin.ext (by
        have h1 : (L_right[k' - 1]).val < q.val := hlt_q
        have h2 : q.val - 1 ≤ (L_right[k' - 1]).val := hge_p
        show (L_right[k' - 1]).val = q.val - 1
        omega)

-- Lifting between `Fin L.length → Fin 2` and pinned words `{u : Fin n → Fin 2 | ∀ i ∈ M, u i = 1}`

private noncomputable def liftWord {n : ℕ} (M : Finset (Fin n)) (p0 : Fin n)
    (b : Fin (orientedFree M p0).length → Fin 2) : Fin n → Fin 2 :=
  let L := orientedFree M p0
  fun q => if h : ∃ k : Fin L.length, L[k.val] = q then b h.choose else 1

private lemma liftWord_get {n : ℕ} (M : Finset (Fin n)) (p0 : Fin n)
    (b : Fin (orientedFree M p0).length → Fin 2) (k : Fin (orientedFree M p0).length) :
    liftWord M p0 b ((orientedFree M p0)[k.val]) = b k := by
  unfold liftWord
  have hex : ∃ j : Fin (orientedFree M p0).length, (orientedFree M p0)[j.val] = (orientedFree M p0)[k.val] :=
    ⟨k, rfl⟩
  rw [dif_pos hex]
  have heq : hex.choose = k :=
    Fin.ext ((List.Nodup.getElem_inj_iff (orientedFree_nodup M p0)).mp hex.choose_spec)
  rw [heq]

private lemma liftWord_mem {n : ℕ} {M : Finset (Fin n)} {p0 : Fin n} (hp0 : p0 ∈ M)
    (b : Fin (orientedFree M p0).length → Fin 2) {q : Fin n} (hq : q ∈ M) :
    liftWord M p0 b q = 1 := by
  unfold liftWord
  have hnot : ¬ ∃ k : Fin (orientedFree M p0).length, (orientedFree M p0)[k.val] = q := by
    rintro ⟨k, hk⟩
    have hmem : q ∈ orientedFree M p0 := hk ▸ List.getElem_mem k.isLt
    exact (mem_orientedFree_iff hp0 q).mp hmem hq
  rw [dif_neg hnot]

private lemma liftWord_update {n : ℕ} (M : Finset (Fin n)) (p0 : Fin n)
    (b : Fin (orientedFree M p0).length → Fin 2) (i : Fin (orientedFree M p0).length) (v : Fin 2) :
    liftWord M p0 (Function.update b i v) =
      Function.update (liftWord M p0 b) ((orientedFree M p0)[i.val]) v := by
  funext q
  by_cases hq : q = (orientedFree M p0)[i.val]
  · subst hq
    rw [liftWord_get, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hq]
    unfold liftWord
    by_cases hex : ∃ k : Fin (orientedFree M p0).length, (orientedFree M p0)[k.val] = q
    · rw [dif_pos hex, dif_pos hex]
      have hne : hex.choose ≠ i := fun h => hq (hex.choose_spec.symm.trans (by rw [h]))
      rw [Function.update_of_ne hne]
    · rw [dif_neg hex, dif_neg hex]

private lemma liftWord_zeros {n : ℕ} {M : Finset (Fin n)} {p0 : Fin n} (hp0 : p0 ∈ M)
    (b : Fin (orientedFree M p0).length → Fin 2) :
    (Finset.univ.filter (fun q : Fin n => q ∉ M ∧ liftWord M p0 b q = 0)).card = zeros b := by
  unfold zeros
  refine Finset.card_bij (fun q hq => ⟨(orientedFree M p0).idxOf q,
    List.idxOf_lt_length_iff.mpr ((mem_orientedFree_iff hp0 q).mpr (Finset.mem_filter.mp hq).2.1)⟩) ?_ ?_ ?_
  · intro q hq
    obtain ⟨_, hqnM, hq0⟩ := Finset.mem_filter.mp hq
    have hmem : q ∈ orientedFree M p0 := (mem_orientedFree_iff hp0 q).mpr hqnM
    have hlt : (orientedFree M p0).idxOf q < (orientedFree M p0).length := List.idxOf_lt_length_iff.mpr hmem
    have hget : (orientedFree M p0)[(orientedFree M p0).idxOf q] = q := List.getElem_idxOf hlt
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← liftWord_get M p0 b ⟨(orientedFree M p0).idxOf q, hlt⟩, hget, hq0]
  · intro q1 hq1 q2 hq2 heq
    have h1 : q1 ∈ orientedFree M p0 := (mem_orientedFree_iff hp0 q1).mpr (Finset.mem_filter.mp hq1).2.1
    have h2 : q2 ∈ orientedFree M p0 := (mem_orientedFree_iff hp0 q2).mpr (Finset.mem_filter.mp hq2).2.1
    have hlt1 : (orientedFree M p0).idxOf q1 < (orientedFree M p0).length := List.idxOf_lt_length_iff.mpr h1
    have hlt2 : (orientedFree M p0).idxOf q2 < (orientedFree M p0).length := List.idxOf_lt_length_iff.mpr h2
    have hval : (orientedFree M p0).idxOf q1 = (orientedFree M p0).idxOf q2 := congrArg Fin.val heq
    rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]
    congr 1
  · intro k hk
    have hbk : b k = 0 := (Finset.mem_filter.mp hk).2
    let q := (orientedFree M p0)[k.val]
    have hq_mem : q ∈ orientedFree M p0 := List.getElem_mem k.isLt
    have hqnM : q ∉ M := (mem_orientedFree_iff hp0 q).mp hq_mem
    have hq0 : liftWord M p0 b q = 0 := by rw [liftWord_get, hbk]
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqnM, hq0⟩, ?_⟩
    exact Fin.ext (List.Nodup.idxOf_getElem (orientedFree_nodup M p0) k.val k.isLt)

private lemma jumps_liftWord_stepDown {n : ℕ} {M : Finset (Fin n)} {p0 : Fin n} (hp0 : p0 ∈ M)
    (b : Fin (orientedFree M p0).length → Fin 2) (h : minH b < height b (orientedFree M p0).length) :
    jumps (liftWord M p0 (stepDown b)) ≤ jumps (liftWord M p0 b) := by
  have hlt := lastMinIdx_lt b h
  let i : Fin (orientedFree M p0).length := ⟨lastMinIdx b, hlt⟩
  have hsd : stepDown b = Function.update b i 1 := by simp [stepDown, h, i]
  rw [hsd, liftWord_update]
  obtain ⟨p, hadj, hp_src⟩ := orientedFree_pred hp0 i.val i.isLt
  have huq : liftWord M p0 b ((orientedFree M p0)[i.val]) = 0 := by
    rw [liftWord_get]
    exact lastMinIdx_bit_zero b h
  have hup : liftWord M p0 b p = 1 := by
    rcases hp_src with hpM | ⟨hk0, hprev⟩
    · exact liftWord_mem hp0 b hpM
    · rw [← hprev]
      have hprev_eq := liftWord_get M p0 b ⟨i.val - 1, by omega⟩
      rw [hprev_eq]
      exact lastMinIdx_prev_bit_one b h hk0
  exact jumps_update_le_of_adj_eq (liftWord M p0 b) ((orientedFree M p0)[i.val]) p huq hup hadj

private lemma stepDown_iter_props {n : ℕ} {M : Finset (Fin n)} {p0 : Fin n} (hp0 : p0 ∈ M) :
    ∀ d : ℕ, ∀ b : Fin (orientedFree M p0).length → Fin 2,
      (d : ℤ) ≤ height b (orientedFree M p0).length - minH b →
      stepUp^[d] (stepDown^[d] b) = b ∧
      zeros (stepDown^[d] b) + d = zeros b ∧
      jumps (liftWord M p0 (stepDown^[d] b)) ≤ jumps (liftWord M p0 b) := by
  intro d
  induction d with
  | zero =>
    intro b _
    exact ⟨rfl, by simp, le_rfl⟩
  | succ d ih =>
    intro b hd
    have hlt : minH b < height b (orientedFree M p0).length := by omega
    obtain ⟨hhr, hmin, _, hup, hzeros⟩ := stepDown_props b hlt
    have hd' : (d : ℤ) ≤ height (stepDown b) (orientedFree M p0).length - minH (stepDown b) := by
      rw [hhr, hmin]; omega
    obtain ⟨ih_inv, ih_z, ih_j⟩ := ih (stepDown b) hd'
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply' stepUp, Function.iterate_succ_apply stepDown, ih_inv, hup]
    · rw [Function.iterate_succ_apply]
      omega
    · rw [Function.iterate_succ_apply]
      exact ih_j.trans (jumps_liftWord_stepDown hp0 b hlt)

/-- Main weight-reflection inequality for words pinned to `1` on a nonempty set `M`. -/
theorem weight_reflection_le {n k : ℕ} (M : Finset (Fin n)) (hM : M.Nonempty) (t : ℕ)
    (ht_le : t ≤ (Finset.univ.filter (fun q : Fin n => q ∉ M)).card)
    (ht_gt : (Finset.univ.filter (fun q : Fin n => q ∉ M)).card < 2 * t) :
    (Finset.univ.filter (fun u : Fin n → Fin 2 =>
      (∀ i ∈ M, u i = 1) ∧ jumps u ≤ k ∧
        (Finset.univ.filter (fun q : Fin n => q ∉ M ∧ u q = 0)).card = t)).card ≤
    (Finset.univ.filter (fun u : Fin n → Fin 2 =>
      (∀ i ∈ M, u i = 1) ∧ jumps u ≤ k ∧
        (Finset.univ.filter (fun q : Fin n => q ∉ M ∧ u q = 0)).card =
          (Finset.univ.filter (fun q : Fin n => q ∉ M)).card - t)).card := by
  obtain ⟨p0, hp0⟩ := hM
  let L := orientedFree M p0
  have hlen : L.length = (Finset.univ.filter (fun q : Fin n => q ∉ M)).card :=
    orientedFree_length hp0
  let d : ℕ := 2 * t - L.length
  let restrict : (Fin n → Fin 2) → (Fin L.length → Fin 2) := fun u i => u (L[i.val])
  let phi : (Fin n → Fin 2) → (Fin n → Fin 2) := fun u => liftWord M p0 (stepDown^[d] (restrict u))
  have hlift_rest : ∀ u : Fin n → Fin 2, (∀ i ∈ M, u i = 1) →
      liftWord M p0 (restrict u) = u := by
    intro u huM
    funext q
    by_cases hqM : q ∈ M
    · rw [liftWord_mem hp0 _ hqM, huM q hqM]
    · have hqL : q ∈ L := (mem_orientedFree_iff hp0 q).mpr hqM
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hqL
      exact liftWord_get M p0 (restrict u) ⟨j, hj⟩
  have hrest_lift : ∀ b : Fin L.length → Fin 2, restrict (liftWord M p0 b) = b := by
    intro b
    funext i
    exact liftWord_get M p0 b i
  have hrest_zeros : ∀ u : Fin n → Fin 2, (∀ i ∈ M, u i = 1) →
      zeros (restrict u) = (Finset.univ.filter (fun q : Fin n => q ∉ M ∧ u q = 0)).card := by
    intro u huM
    rw [← liftWord_zeros hp0 (restrict u), hlift_rest u huM]
  refine Finset.card_le_card_of_injOn phi ?_ ?_
  · intro u hu
    obtain ⟨_, huM, huj, huz⟩ := Finset.mem_filter.mp hu
    have hzb : zeros (restrict u) = t := by rw [hrest_zeros u huM, huz]
    have hd_le : (d : ℤ) ≤ height (restrict u) L.length - minH (restrict u) := by
      rw [height_full, hzb]
      have hmin0 := minH_le_zero (restrict u)
      have hlt : L.length < 2 * t := by omega
      dsimp [d]
      omega
    obtain ⟨_, hsd_z, hsd_j⟩ := stepDown_iter_props hp0 d (restrict u) hd_le
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro i hiM
      exact liftWord_mem hp0 _ hiM
    · rw [hlift_rest u huM] at hsd_j
      exact hsd_j.trans huj
    · rw [liftWord_zeros hp0, ← hlen]
      rw [hzb] at hsd_z
      have hd_def : d = 2 * t - L.length := rfl
      have hle : t ≤ L.length := by omega
      have hlt : L.length < 2 * t := by omega
      omega
  · intro u1 hu1 u2 hu2 heq
    obtain ⟨_, hu1M, _, hu1z⟩ := Finset.mem_filter.mp hu1
    obtain ⟨_, hu2M, _, hu2z⟩ := Finset.mem_filter.mp hu2
    have h1 : (d : ℤ) ≤ height (restrict u1) L.length - minH (restrict u1) := by
      rw [height_full, hrest_zeros u1 hu1M, hu1z]
      have := minH_le_zero (restrict u1)
      dsimp [d]; omega
    have h2 : (d : ℤ) ≤ height (restrict u2) L.length - minH (restrict u2) := by
      rw [height_full, hrest_zeros u2 hu2M, hu2z]
      have := minH_le_zero (restrict u2)
      dsimp [d]; omega
    have hstep_eq : stepDown^[d] (restrict u1) = stepDown^[d] (restrict u2) := by
      have h := congrArg restrict heq
      simpa [phi, hrest_lift] using h
    have hrest_eq : restrict u1 = restrict u2 := by
      rw [← (stepDown_iter_props hp0 d (restrict u1) h1).1,
        ← (stepDown_iter_props hp0 d (restrict u2) h2).1, hstep_eq]
    rw [← hlift_rest u1 hu1M, ← hlift_rest u2 hu2M, hrest_eq]

/-- Uniform surplus inequality: holds for ALL `n, k, d, y` with `2 * d < n`! -/
theorem uniform_surplus_le (n k d : ℕ) (y : Fin n → Fin 2) (hd : 2 * d < n) :
    let uniform (x : Fin n → Fin 2) := ∀ i j, y i = 0 → y j = 0 → x i = x j
    let marked := Finset.univ.filter (fun x => jumps x ≤ k ∧ hammingDist x y ≤ d)
    let constant : Finset (Fin n → Fin 2) :=
      Finset.univ.filter (fun x => jumps x ≤ k ∧ hammingDist x (fun _ => 1) ≤ d)
    ((marked \ constant).filter uniform).card ≤ ((constant \ marked).filter uniform).card := by
  intro uniform marked constant
  let M : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => y i = 0)
  let F : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i ∉ M)
  have hMF_card : M.card + F.card = n := by
    have h1 : ((Finset.univ : Finset (Fin n)).filter (fun i => i ∈ M)).card +
        ((Finset.univ : Finset (Fin n)).filter (fun i => ¬ i ∈ M)).card =
        (Finset.univ : Finset (Fin n)).card :=
      Finset.card_filter_add_card_filter_not _
    have hM_eq : Finset.univ.filter (fun i : Fin n => i ∈ M) = M := by ext i; simp
    rw [hM_eq, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  by_cases hM : M.Nonempty
  · have hdist_all : ∀ x : Fin n → Fin 2, ∀ c : Fin 2, (∀ i ∈ M, x i = c) →
        hammingDist x y = (if c = 0 then 0 else M.card) + (F.filter (fun i => x i = 0)).card ∧
        hammingDist x (fun _ => 1) = (if c = 0 then M.card else 0) + (F.filter (fun i => x i = 0)).card := by
      intro x c hxc
      have hsplit : ∀ g : Fin n → Fin 2,
          hammingDist x g = (M.filter (fun i => x i ≠ g i)).card + (F.filter (fun i => x i ≠ g i)).card := by
        intro g
        rw [hammingDist]
        have hu : Finset.univ.filter (fun i => x i ≠ g i) =
            (M.filter (fun i => x i ≠ g i)) ∪ (F.filter (fun i => x i ≠ g i)) := by
          ext i
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          tauto
        rw [hu, Finset.card_union_of_disjoint]
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi2).1).2 (Finset.mem_filter.mp hi1).1
      have hFy : F.filter (fun i => x i ≠ y i) = F.filter (fun i => x i = 0) := by
        ext i
        simp only [F, M, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hy0, hne⟩
          have hy1 : y i = 1 := (fin2_eq_zero_or_one (y i)).resolve_left hy0
          rw [hy1] at hne
          exact ⟨hy0, (fin2_eq_zero_or_one (x i)).resolve_right hne⟩
        · rintro ⟨hy0, hx0⟩
          have hy1 : y i = 1 := (fin2_eq_zero_or_one (y i)).resolve_left hy0
          rw [hy1, hx0]
          exact ⟨by decide, by decide⟩
      have hF1 : F.filter (fun i => x i ≠ 1) = F.filter (fun i => x i = 0) := by
        ext i
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hi, hne⟩; exact ⟨hi, (fin2_eq_zero_or_one (x i)).resolve_right hne⟩
        · rintro ⟨hi, hx0⟩; rw [hx0]; exact ⟨hi, by decide⟩
      constructor
      · rw [hsplit y, hFy]
        congr 1
        rcases fin2_eq_zero_or_one c with rfl | rfl
        · rw [if_pos rfl, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i hi
          rw [hxc i hi, (Finset.mem_filter.mp hi).2]; simp
        · rw [if_neg (by decide)]
          have heq : M.filter (fun i => x i ≠ y i) = M := by
            rw [Finset.filter_eq_self]
            intro i hi
            rw [hxc i hi, (Finset.mem_filter.mp hi).2]; decide
          rw [heq]
      · rw [hsplit (fun _ => 1), hF1]
        congr 1
        rcases fin2_eq_zero_or_one c with rfl | rfl
        · rw [if_pos rfl]
          have heq : M.filter (fun i => x i ≠ 1) = M := by
            rw [Finset.filter_eq_self]
            intro i hi
            rw [hxc i hi]; decide
          rw [heq]
        · rw [if_neg (by decide), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i hi
          rw [hxc i hi]; simp
    -- Characterize lost ∩ uniform and gained ∩ uniform
    let wF (x : Fin n → Fin 2) : ℕ := (F.filter (fun i => x i = 0)).card
    have hlost_char : ∀ x, x ∈ (marked \ constant).filter uniform ↔
        (∀ i ∈ M, x i = 0) ∧ jumps x ≤ k ∧ wF x ≤ d ∧ d < M.card + wF x := by
      intro x
      simp only [marked, constant, uniform, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
        true_and, not_and, not_le]
      constructor
      · rintro ⟨⟨⟨hj, hxy⟩, hnot⟩, hunif⟩
        have hx1 : d < hammingDist x (fun _ => 1) := hnot hj
        obtain ⟨p0, hp0⟩ := hM
        have hconst : ∀ i ∈ M, x i = x p0 := fun i hi =>
          hunif i p0 (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hp0).2
        rcases fin2_eq_zero_or_one (x p0) with h0 | h1
        · rw [h0] at hconst
          obtain ⟨hd1, hd2⟩ := hdist_all x 0 hconst
          simp only [if_true, zero_add] at hd1 hd2
          exact ⟨hconst, hj, by dsimp only [wF]; omega, by dsimp only [wF]; omega⟩
        · rw [h1] at hconst
          obtain ⟨hd1, hd2⟩ := hdist_all x 1 hconst
          simp only [show (1 : Fin 2) ≠ 0 by decide, if_false, zero_add] at hd1 hd2
          omega
      · rintro ⟨hx0, hj, hw1, hw2⟩
        obtain ⟨hd1, hd2⟩ := hdist_all x 0 hx0
        simp only [if_true, zero_add] at hd1 hd2
        refine ⟨⟨⟨hj, by dsimp only [wF] at hw1; omega⟩, fun _ => by dsimp only [wF] at hw2; omega⟩, ?_⟩
        intro i j hi hj0
        rw [hx0 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩),
          hx0 j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩)]
    have hgained_char : ∀ x, x ∈ (constant \ marked).filter uniform ↔
        (∀ i ∈ M, x i = 1) ∧ jumps x ≤ k ∧ wF x ≤ d ∧ d < M.card + wF x := by
      intro x
      simp only [marked, constant, uniform, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
        true_and, not_and, not_le]
      constructor
      · rintro ⟨⟨⟨hj, hx1⟩, hnot⟩, hunif⟩
        have hxy : d < hammingDist x y := hnot hj
        obtain ⟨p0, hp0⟩ := hM
        have hconst : ∀ i ∈ M, x i = x p0 := fun i hi =>
          hunif i p0 (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hp0).2
        rcases fin2_eq_zero_or_one (x p0) with h0 | h1
        · rw [h0] at hconst
          obtain ⟨hd1, hd2⟩ := hdist_all x 0 hconst
          simp only [if_true, zero_add] at hd1 hd2
          omega
        · rw [h1] at hconst
          obtain ⟨hd1, hd2⟩ := hdist_all x 1 hconst
          simp only [show (1 : Fin 2) ≠ 0 by decide, if_false, zero_add] at hd1 hd2
          exact ⟨hconst, hj, by dsimp only [wF]; omega, by dsimp only [wF]; omega⟩
      · rintro ⟨hx1, hj, hw1, hw2⟩
        obtain ⟨hd1, hd2⟩ := hdist_all x 1 hx1
        simp only [show (1 : Fin 2) ≠ 0 by decide, if_false, zero_add] at hd1 hd2
        refine ⟨⟨⟨hj, by dsimp only [wF] at hw1; omega⟩, fun _ => by dsimp only [wF] at hw2; omega⟩, ?_⟩
        intro i j hi hj0
        rw [hx1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩),
          hx1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩)]
    -- Decompose both sides by fiber over wF(x), and flip lost via x ↦ flipBit ∘ x
    let slice (t : ℕ) : Finset (Fin n → Fin 2) :=
      Finset.univ.filter (fun u : Fin n → Fin 2 =>
        (∀ i ∈ M, u i = 1) ∧ jumps u ≤ k ∧ wF u = t)
    let W : Finset ℕ := (Finset.range (F.card + 1)).filter (fun w => w ≤ d ∧ d < M.card + w)
    let W' : Finset ℕ := W.image (fun w => F.card - w)
    have hlost_eq : ((marked \ constant).filter uniform).card = ∑ t ∈ W', (slice t).card := by
      have hbij : ((marked \ constant).filter uniform).card =
          (Finset.univ.filter (fun u : Fin n → Fin 2 =>
            (∀ i ∈ M, u i = 1) ∧ jumps u ≤ k ∧ wF u ∈ W')).card := by
        refine Finset.card_bij (fun x _ => fun i => flipBit (x i)) ?_ ?_ ?_
        · intro x hx
          obtain ⟨hx0, hj, hw1, hw2⟩ := (hlost_char x).mp hx
          have hw_le : wF x ≤ F.card := Finset.card_filter_le _ _
          have hwf_flip : wF (fun i => flipBit (x i)) = F.card - wF x := by
            have hsum : (F.filter (fun i => x i = 0)).card +
                (F.filter (fun i => ¬ x i = 0)).card = F.card :=
              Finset.card_filter_add_card_filter_not _
            have heq : F.filter (fun i => flipBit (x i) = 0) = F.filter (fun i => ¬ x i = 0) := by
              ext i
              simp only [Finset.mem_filter]
              dsimp only [flipBit]
              constructor
              · rintro ⟨hi, h⟩
                refine ⟨hi, fun h0 => ?_⟩
                rw [if_pos h0] at h; exact (by decide : (1 : Fin 2) ≠ 0) h
              · rintro ⟨hi, hne⟩
                rw [if_neg hne]; exact ⟨hi, rfl⟩
            change (F.filter (fun i => flipBit (x i) = 0)).card = F.card - (F.filter (fun i => x i = 0)).card
            rw [heq]; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · intro i hiM; dsimp only; rw [hx0 i hiM]; rfl
          · rw [jumps_flip]; exact hj
          · rw [hwf_flip]
            exact Finset.mem_image.mpr ⟨wF x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hw1, hw2⟩, rfl⟩
        · intro x1 _ x2 _ heq
          funext i
          exact (flipBit_eq_iff (x1 i) (x2 i)).mp (congrFun heq i)
        · intro u hu
          obtain ⟨_, hu1, huj, huW'⟩ := Finset.mem_filter.mp hu
          obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp huW'
          obtain ⟨hwr, hw1, hw2⟩ := Finset.mem_filter.mp hw
          have hw_le : w ≤ F.card := by rw [Finset.mem_range] at hwr; omega
          let x : Fin n → Fin 2 := fun i => flipBit (u i)
          have hwf_x : wF x = w := by
            have hsum : (F.filter (fun i => u i = 0)).card +
                (F.filter (fun i => ¬ u i = 0)).card = F.card :=
              Finset.card_filter_add_card_filter_not _
            have heq : F.filter (fun i => x i = 0) = F.filter (fun i => ¬ u i = 0) := by
              ext i
              simp only [Finset.mem_filter]
              dsimp only [x, flipBit]
              constructor
              · rintro ⟨hi, h⟩
                refine ⟨hi, fun h0 => ?_⟩
                rw [if_pos h0] at h; exact (by decide : (1 : Fin 2) ≠ 0) h
              · rintro ⟨hi, hne⟩
                rw [if_neg hne]; exact ⟨hi, rfl⟩
            change (F.filter (fun i => x i = 0)).card = w
            rw [heq]
            change F.card - w = (F.filter (fun i => u i = 0)).card at hw_eq
            omega
          refine ⟨x, (hlost_char x).mpr ⟨fun i hiM => by simp [x, hu1 i hiM, flipBit],
            by simpa [x, jumps_flip] using huj, hwf_x ▸ hw1, hwf_x ▸ hw2⟩, ?_⟩
          funext i; exact flipBit_invol (u i)
      rw [hbij]
      have hbiUnion : Finset.univ.filter (fun u : Fin n → Fin 2 =>
          (∀ i ∈ M, u i = 1) ∧ jumps u ≤ k ∧ wF u ∈ W') = W'.biUnion slice := by
        ext u
        simp [slice]
        tauto
      rw [hbiUnion, Finset.card_biUnion]
      intro t1 _ t2 _ hne
      change Disjoint (slice t1) (slice t2)
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact hne ((Finset.mem_filter.mp hu1).2.2.2.symm.trans (Finset.mem_filter.mp hu2).2.2.2)
    have hgained_eq : ((constant \ marked).filter uniform).card = ∑ w ∈ W, (slice w).card := by
      have hbiUnion : (constant \ marked).filter uniform = W.biUnion slice := by
        ext u
        rw [hgained_char, Finset.mem_biUnion]
        constructor
        · rintro ⟨hu1, huj, hw1, hw2⟩
          have hw_le : wF u ≤ F.card := Finset.card_filter_le _ _
          exact ⟨wF u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hw1, hw2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu1, huj, rfl⟩⟩
        · rintro ⟨w, hw, hu⟩
          obtain ⟨_, hw1, hw2⟩ := Finset.mem_filter.mp hw
          obtain ⟨_, hu1, huj, huw⟩ := Finset.mem_filter.mp hu
          exact ⟨hu1, huj, huw ▸ hw1, huw ▸ hw2⟩
      rw [hbiUnion, Finset.card_biUnion]
      intro t1 _ t2 _ hne
      change Disjoint (slice t1) (slice t2)
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact hne ((Finset.mem_filter.mp hu1).2.2.2.symm.trans (Finset.mem_filter.mp hu2).2.2.2)
    rw [hlost_eq, hgained_eq]
    rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := W') (s₂ := W)),
      ← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := W') (s₂ := W))]
    -- Cancel W' ∩ W; match W' \ W bijectively into W \ W' via t ↦ F.card - t
    suffices hdiff : ∑ t ∈ W' \ (W' ∩ W), (slice t).card ≤ ∑ w ∈ W \ (W' ∩ W), (slice w).card by
      omega
    have himg : (W' \ (W' ∩ W)).image (fun t => F.card - t) ⊆ W \ (W' ∩ W) := by
      intro w hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨htW', htnI⟩ := Finset.mem_sdiff.mp ht
      have htnW : t ∉ W := fun h => htnI (Finset.mem_inter.mpr ⟨htW', h⟩)
      obtain ⟨w0, hw0W, hw0_eq⟩ := Finset.mem_image.mp htW'
      obtain ⟨hw0r, _, _⟩ := Finset.mem_filter.mp hw0W
      have hw0_le : w0 ≤ F.card := by rw [Finset.mem_range] at hw0r; omega
      have hsub_eq : F.card - t = w0 := by omega
      rw [hsub_eq]
      refine Finset.mem_sdiff.mpr ⟨hw0W, fun hI => ?_⟩
      have hw0W' : w0 ∈ W' := (Finset.mem_inter.mp hI).1
      obtain ⟨w1, hw1W, hw1_eq⟩ := Finset.mem_image.mp hw0W'
      obtain ⟨hw1r, _, _⟩ := Finset.mem_filter.mp hw1W
      have hw1_le : w1 ≤ F.card := by rw [Finset.mem_range] at hw1r; omega
      have htw1 : t = w1 := by omega
      exact htnW (htw1 ▸ hw1W)
    have hinj : Set.InjOn (fun t => F.card - t) (↑(W' \ (W' ∩ W)) : Set ℕ) := by
      intro t1 ht1 t2 ht2 heq
      obtain ⟨w1, hw1, h1⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp ht1)).1
      obtain ⟨w2, hw2, h2⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp ht2)).1
      have hw1_le : w1 ≤ F.card := by have := (Finset.mem_filter.mp hw1).1; rw [Finset.mem_range] at this; omega
      have hw2_le : w2 ≤ F.card := by have := (Finset.mem_filter.mp hw2).1; rw [Finset.mem_range] at this; omega
      dsimp only at heq
      omega
    let fcard : ℕ → ℕ := fun w => (slice w).card
    have hstep1 : ∑ t ∈ W' \ (W' ∩ W), fcard t ≤ ∑ t ∈ W' \ (W' ∩ W), fcard (F.card - t) := by
      refine Finset.sum_le_sum fun t ht => ?_
      obtain ⟨htW', htnI⟩ := Finset.mem_sdiff.mp ht
      have htnW : t ∉ W := fun h => htnI (Finset.mem_inter.mpr ⟨htW', h⟩)
      obtain ⟨w0, hw0W, hw0_eq⟩ := Finset.mem_image.mp htW'
      obtain ⟨hw0r, hw0_le_d, hw0_gt_d⟩ := Finset.mem_filter.mp hw0W
      have hw0_le_F : w0 ≤ F.card := by rw [Finset.mem_range] at hw0r; omega
      have ht_le_F : t ≤ F.card := by omega
      have ht_gt_d : d < t := by
        by_contra hle
        have ht_le_d : t ≤ d := by omega
        have ht_mem_W : t ∈ W := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), ht_le_d, by omega⟩
        exact htnW ht_mem_W
      have ht_gt_half : F.card < 2 * t := by omega
      have hwr := weight_reflection_le (k := k) M hM t ht_le_F ht_gt_half
      have hslice_eq : ∀ s, slice s = Finset.univ.filter (fun u : Fin n → Fin 2 =>
          (∀ i ∈ M, u i = 1) ∧ jumps u ≤ k ∧
            (Finset.univ.filter (fun q : Fin n => q ∉ M ∧ u q = 0)).card = s) := by
        intro s
        ext u
        have hwf_eq : wF u = (Finset.univ.filter (fun q : Fin n => q ∉ M ∧ u q = 0)).card := by
          change (F.filter (fun i => u i = 0)).card = _
          congr 1; ext q; simp [F]
        simp [slice, hwf_eq]
      dsimp [fcard]
      rw [hslice_eq t, hslice_eq (F.card - t)]
      exact hwr
    have hstep2 : ∑ w ∈ (W' \ (W' ∩ W)).image (fun t => F.card - t), fcard w =
        ∑ t ∈ W' \ (W' ∩ W), fcard (F.card - t) :=
      Finset.sum_image hinj
    have hstep3 : ∑ w ∈ (W' \ (W' ∩ W)).image (fun t => F.card - t), fcard w ≤
        ∑ w ∈ W \ (W' ∩ W), fcard w :=
      Finset.sum_le_sum_of_subset himg
    exact hstep1.trans (hstep2.symm.trans_le hstep3)
  · -- M is empty: y = fun _ => 1, so marked = constant and lost = ∅
    have hy1 : y = fun _ => 1 := by
      funext i
      have hi : i ∉ M := fun h => hM ⟨i, h⟩
      have hy0 : y i ≠ 0 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      exact (fin2_eq_zero_or_one (y i)).resolve_left hy0
    subst hy1
    simp [marked, constant]


private lemma flipBit_ne_iff (a b : Fin 2) : flipBit a ≠ b ↔ a = b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma hammingDist_flip_add {n : ℕ} (x y : Fin n → Fin 2) :
    hammingDist x y + hammingDist (fun i => flipBit (x i)) y = n := by
  rw [hammingDist, hammingDist]
  have heq : Finset.univ.filter (fun i : Fin n => flipBit (x i) ≠ y i) =
      Finset.univ.filter (fun i : Fin n => ¬ x i ≠ y i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    exact flipBit_ne_iff (x i) (y i)
  rw [heq]
  have hsum : (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card +
      (Finset.univ.filter (fun i : Fin n => ¬ x i ≠ y i)).card =
      (Finset.univ : Finset (Fin n)).card :=
    Finset.card_filter_add_card_filter_not _
  simpa using hsum

theorem volume_eq_midpoint (n k d : ℕ) (y : Fin n → Fin 2) (hn : n = 2 * d + 1) :
    2 * volume n k d y = (Finset.univ.filter (fun x : Fin n → Fin 2 => jumps x ≤ k)).card := by
  let S : Finset (Fin n → Fin 2) := Finset.univ.filter (fun x => jumps x ≤ k)
  let S1 : Finset (Fin n → Fin 2) := S.filter (fun x => hammingDist x y ≤ d)
  let S2 : Finset (Fin n → Fin 2) := S.filter (fun x => ¬ hammingDist x y ≤ d)
  have hS1_eq : S1 = Finset.univ.filter (fun x : Fin n → Fin 2 => jumps x ≤ k ∧ hammingDist x y ≤ d) := by
    ext x; simp [S1, S]
  have hvol : volume n k d y = S1.card := by
    rw [hS1_eq]; rfl
  have hpart : S1.card + S2.card = S.card := Finset.card_filter_add_card_filter_not _
  have hbij : S1.card = S2.card := by
    refine Finset.card_bij (fun x _ => fun i => flipBit (x i)) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxS, hxd⟩ := Finset.mem_filter.mp hx
      have hxj : jumps x ≤ k := (Finset.mem_filter.mp hxS).2
      have hsum := hammingDist_flip_add x y
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [jumps_flip]; exact hxj
      · omega
    · intro x1 _ x2 _ heq
      funext i
      exact (flipBit_eq_iff (x1 i) (x2 i)).mp (congrFun heq i)
    · intro u hu
      obtain ⟨huS, hud⟩ := Finset.mem_filter.mp hu
      have huj : jumps u ≤ k := (Finset.mem_filter.mp huS).2
      let x : Fin n → Fin 2 := fun i => flipBit (u i)
      have hsum := hammingDist_flip_add u y
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
      · dsimp only [x]; rw [jumps_flip]; exact huj
      · change hammingDist (fun i => flipBit (u i)) y ≤ d; omega
      · funext i; exact flipBit_invol (u i)
  rw [hvol]
  change 2 * S1.card = S.card
  omega

theorem hammingDist_eq_of_two_marks_mixed {n : ℕ} (y x : Fin n → Fin 2)
    (h2 : hammingDist y (fun _ => 1) = 2)
    (hmix : ¬ ∀ i j, y i = 0 → y j = 0 → x i = x j) :
    hammingDist x y = hammingDist x (fun _ => 1) := by
  let M : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => y i = 0)
  let F : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i ∉ M)
  have hM_card : M.card = 2 := by
    have heq : M = Finset.univ.filter (fun i : Fin n => y i ≠ (fun _ => 1) i) := by
      ext i
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases fin2_eq_zero_or_one (y i) with h | h <;> simp [h]
    rw [heq]; exact h2
  push Not at hmix
  obtain ⟨i1, i2, hi1, hi2, hxne⟩ := hmix
  have hi12 : i1 ≠ i2 := fun h => hxne (h ▸ rfl)
  have hM_eq : M = ({i1, i2} : Finset (Fin n)) := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩
      · rw [Finset.mem_singleton.mp hi']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2⟩
    · rw [hM_card, Finset.card_pair hi12]
  have hsplit : ∀ g : Fin n → Fin 2,
      hammingDist x g = (M.filter (fun i => x i ≠ g i)).card + (F.filter (fun i => x i ≠ g i)).card := by
    intro g
    rw [hammingDist]
    have hu : Finset.univ.filter (fun i => x i ≠ g i) =
        (M.filter (fun i => x i ≠ g i)) ∪ (F.filter (fun i => x i ≠ g i)) := by
      ext i
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      tauto
    rw [hu, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
  have hFeq : F.filter (fun i => x i ≠ y i) = F.filter (fun i => x i ≠ (fun _ => 1) i) := by
    ext i
    simp only [F, M, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hy0, hne⟩
      have hy1 : y i = 1 := (fin2_eq_zero_or_one (y i)).resolve_left hy0
      exact ⟨hy0, hy1 ▸ hne⟩
    · rintro ⟨hy0, hne⟩
      have hy1 : y i = 1 := (fin2_eq_zero_or_one (y i)).resolve_left hy0
      exact ⟨hy0, hy1.symm ▸ hne⟩
  have hMeq : (M.filter (fun i => x i ≠ y i)).card = (M.filter (fun i => x i ≠ (fun _ => 1) i)).card := by
    rw [hM_eq]
    rcases fin2_eq_zero_or_one (x i1) with h1 | h1 <;> rcases fin2_eq_zero_or_one (x i2) with h2' | h2'
    · exact absurd (h1.trans h2'.symm) hxne
    · have hL : ({i1, i2} : Finset (Fin n)).filter (fun i => x i ≠ y i) = {i2} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hne⟩
          · exact absurd (h1.trans hi1.symm) hne
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, by rw [h2', hi2]; decide⟩
      have hR : ({i1, i2} : Finset (Fin n)).filter (fun i => x i ≠ (fun _ => 1) i) = {i1} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hne⟩
          · rfl
          · exact absurd h2' hne
        · rintro rfl; exact ⟨Or.inl rfl, by rw [h1]; decide⟩
      rw [hL, hR, Finset.card_singleton, Finset.card_singleton]
    · have hL : ({i1, i2} : Finset (Fin n)).filter (fun i => x i ≠ y i) = {i1} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hne⟩
          · rfl
          · exact absurd (h2'.trans hi2.symm) hne
        · rintro rfl; exact ⟨Or.inl rfl, by rw [h1, hi1]; decide⟩
      have hR : ({i1, i2} : Finset (Fin n)).filter (fun i => x i ≠ (fun _ => 1) i) = {i2} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hne⟩
          · exact absurd h1 hne
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, by rw [h2']; decide⟩
      rw [hL, hR, Finset.card_singleton, Finset.card_singleton]
    · exact absurd (h1.trans h2'.symm) hxne
  rw [hsplit y, hsplit (fun _ => 1), hMeq, hFeq]

end MO491521Core

theorem OMA.solution : OMA.R_mo_491521_R4.H1 := by
  classical
  intro n k d y hd hcase
  rcases hcase with hmid | h2
  · have h1 := MO491521Core.volume_eq_midpoint n k d y hmid
    have h2 := MO491521Core.volume_eq_midpoint n k d (fun _ => 1) hmid
    omega
  · let uniform (x : Fin n → Fin 2) := ∀ i j, y i = 0 → y j = 0 → x i = x j
    let marked : Finset (Fin n → Fin 2) :=
      Finset.univ.filter (fun x => OMA.S_mo_491521.jumps x ≤ k ∧ hammingDist x y ≤ d)
    let constant : Finset (Fin n → Fin 2) :=
      Finset.univ.filter (fun x => OMA.S_mo_491521.jumps x ≤ k ∧ hammingDist x (fun _ => 1) ≤ d)
    have hunif : ((marked \ constant).filter uniform).card ≤ ((constant \ marked).filter uniform).card :=
      MO491521Core.uniform_surplus_le n k d y hd
    have hmix_lost : ((marked \ constant).filter (fun x => ¬ uniform x)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hnu
      have hdeq := MO491521Core.hammingDist_eq_of_two_marks_mixed y x h2 hnu
      obtain ⟨hm, hnc⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨_, hj, hxy⟩ := Finset.mem_filter.mp hm
      exact hnc (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hj, hdeq ▸ hxy⟩)
    have hmix_gain : ((constant \ marked).filter (fun x => ¬ uniform x)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hnu
      have hdeq := MO491521Core.hammingDist_eq_of_two_marks_mixed y x h2 hnu
      obtain ⟨hc, hnm⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨_, hj, hx1⟩ := Finset.mem_filter.mp hc
      exact hnm (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hj, hdeq.symm ▸ hx1⟩)
    have hpl : ((marked \ constant).filter uniform).card +
        ((marked \ constant).filter (fun x => ¬ uniform x)).card = (marked \ constant).card :=
      Finset.card_filter_add_card_filter_not _
    have hpg : ((constant \ marked).filter uniform).card +
        ((constant \ marked).filter (fun x => ¬ uniform x)).card = (constant \ marked).card :=
      Finset.card_filter_add_card_filter_not _
    have hs := Finset.card_sdiff_add_card_inter marked constant
    have ht := Finset.card_sdiff_add_card_inter constant marked
    rw [Finset.inter_comm constant marked] at ht
    change marked.card ≤ constant.card
    omega
