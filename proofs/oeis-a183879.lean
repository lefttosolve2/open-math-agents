import OMAStatements.S_oeis_a183879

namespace OMA.Proof_oeis_a183879

open OMA.S_oeis_a183879

private def count {m : ℕ} (w : Fin m → Fin 5) (r : Fin 5) : ℕ :=
  (Finset.univ.filter (fun i => w i = r)).card

private lemma count_eq_sum {m : ℕ} (w : Fin m → Fin 5) (r : Fin 5) :
    count w r = ∑ i : Fin m, if w i = r then 1 else 0 := by
  unfold count
  rw [Finset.card_filter]

private lemma sum_count {m : ℕ} (w : Fin m → Fin 5) :
    ∑ r : Fin 5, count w r = m := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin 5))) (f := w) (fun _ _ => Finset.mem_univ _)
  simpa [count] using h.symm

private lemma count_snoc {m : ℕ} (w : Fin m → Fin 5) (r x : Fin 5) :
    count (Fin.snoc w r) x = count w x + if r = x then 1 else 0 := by
  rw [count_eq_sum, count_eq_sum, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private def exactWords (m : ℕ) (c : Fin 5 → ℕ) : Finset (Fin m → Fin 5) :=
  Finset.univ.filter (fun w => ∀ r, count w r = c r)

private lemma card_exactWords : ∀ (m : ℕ) (c : Fin 5 → ℕ),
    (∑ r : Fin 5, c r = m) →
    (exactWords m c).card * ∏ r : Fin 5, (c r).factorial = m.factorial
  | 0, c, hc => by
    have hc0 : ∀ r : Fin 5, c r = 0 := by
      intro r
      have hle : c r ≤ ∑ x : Fin 5, c x :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      omega
    have heq : exactWords 0 c = Finset.univ := by
      ext w
      simp [exactWords, count, hc0]
    simp [heq, hc0]
  | m + 1, c, hc => by
    have hpart : (exactWords (m + 1) c).card =
        ∑ r : Fin 5, ((exactWords (m + 1) c).filter (fun w => w (Fin.last m) = r)).card := by
      exact Finset.card_eq_sum_card_fiberwise (f := fun w : Fin (m + 1) → Fin 5 => w (Fin.last m))
        (fun _ _ => Finset.mem_univ _)
    rw [hpart, Finset.sum_mul]
    have hterm : ∀ r : Fin 5,
        ((exactWords (m + 1) c).filter (fun w => w (Fin.last m) = r)).card *
          ∏ x : Fin 5, (c x).factorial = c r * m.factorial := by
      intro r
      by_cases hcr : c r = 0
      · have hempty : (exactWords (m + 1) c).filter (fun w => w (Fin.last m) = r) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          simp only [Finset.mem_filter, exactWords, Finset.mem_univ, true_and] at hw
          have hpos : 0 < count w r := by
            rw [count, Finset.card_pos]
            exact ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩⟩
          have := hw.1 r
          omega
        rw [hempty, Finset.card_empty, zero_mul, hcr, zero_mul]
      · set c' : Fin 5 → ℕ := Function.update c r (c r - 1)
        have hbij : ((exactWords (m + 1) c).filter (fun w => w (Fin.last m) = r)).card =
            (exactWords m c').card := by
          refine Finset.card_bij (fun w _ => Fin.init w) ?_ ?_ ?_
          · intro w hw
            simp only [Finset.mem_filter, exactWords, Finset.mem_univ, true_and] at hw ⊢
            intro x
            have hsnoc : Fin.snoc (Fin.init w) r = w := by
              rw [← hw.2]; exact Fin.snoc_init_self w
            have hcnt := count_snoc (Fin.init w) r x
            rw [hsnoc, hw.1 x] at hcnt
            by_cases hxr : x = r
            · subst hxr; simp only [c', Function.update_self, ↓reduceIte] at hcnt ⊢; omega
            · have hrx : r ≠ x := Ne.symm hxr
              simp only [c', Function.update_of_ne hxr, hrx, ↓reduceIte, add_zero] at hcnt ⊢
              omega
          · intro w₁ hw₁ w₂ hw₂ heq
            simp only [Finset.mem_filter] at hw₁ hw₂
            have h1 : Fin.snoc (Fin.init w₁) r = w₁ := by rw [← hw₁.2]; exact Fin.snoc_init_self w₁
            have h2 : Fin.snoc (Fin.init w₂) r = w₂ := by rw [← hw₂.2]; exact Fin.snoc_init_self w₂
            rw [← h1, ← h2, heq]
          · intro u hu
            simp only [exactWords, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            refine ⟨Fin.snoc u r, ?_, by simp [Fin.init_snoc]⟩
            simp only [Finset.mem_filter, exactWords, Finset.mem_univ, true_and, Fin.snoc_last,
              and_true]
            intro x
            rw [count_snoc, hu x]
            by_cases hxr : x = r
            · subst hxr; simp only [c', Function.update_self, ↓reduceIte]; omega
            · have hrx : r ≠ x := Ne.symm hxr
              simp only [c', Function.update_of_ne hxr, hrx, ↓reduceIte, add_zero]
        have hsum' : ∑ x : Fin 5, c' x = m := by
          have h1 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ r)
          have h2 := Finset.add_sum_erase Finset.univ c' (Finset.mem_univ r)
          have h3 : ∑ x ∈ Finset.univ.erase r, c' x = ∑ x ∈ Finset.univ.erase r, c x := by
            refine Finset.sum_congr rfl fun x hx => ?_
            exact Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
          have hcr' : c' r = c r - 1 := Function.update_self r (c r - 1) c
          rw [hcr', h3] at h2
          omega
        have hprod : ∏ x : Fin 5, (c x).factorial = c r * ∏ x : Fin 5, (c' x).factorial := by
          rw [← Finset.mul_prod_erase Finset.univ (fun x => (c x).factorial) (Finset.mem_univ r),
              ← Finset.mul_prod_erase Finset.univ (fun x => (c' x).factorial) (Finset.mem_univ r)]
          have h3 : ∏ x ∈ Finset.univ.erase r, (c' x).factorial =
              ∏ x ∈ Finset.univ.erase r, (c x).factorial := by
            refine Finset.prod_congr rfl fun x hx => ?_
            simp only [c', Function.update_of_ne (Finset.ne_of_mem_erase hx)]
          rw [h3]
          simp only [c', Function.update_self]
          rw [← mul_assoc, Nat.mul_factorial_pred hcr]
        rw [hbij, hprod, mul_left_comm, card_exactWords m c' hsum']
    calc
      ∑ r : Fin 5, ((exactWords (m + 1) c).filter (fun w => w (Fin.last m) = r)).card *
          ∏ x : Fin 5, (c x).factorial
        = ∑ r : Fin 5, c r * m.factorial := Finset.sum_congr rfl (fun r _ => hterm r)
      _ = (∑ r : Fin 5, c r) * m.factorial := (Finset.sum_mul _ _ _).symm
      _ = (m + 1) * m.factorial := by rw [hc]
      _ = (m + 1).factorial := rfl

private def sig {m : ℕ} (w : Fin m → Fin 5) : Fin 5 → Fin 4 :=
  fun r => ⟨min (count w r) 3, by omega⟩

private def ValidSig (s : Fin 5 → Fin 4) : Prop :=
  ∀ r : Fin 5, s r ≠ 0 →
    ∃ a b : Fin 5, a + b = r ∧
      if a = b then
        if a = r then 3 ≤ (s a : ℕ) else 2 ≤ (s a : ℕ)
      else
        (if a = r then 2 else 1) ≤ (s a : ℕ) ∧ (if b = r then 2 else 1) ≤ (s b : ℕ)

private instance (s : Fin 5 → Fin 4) : Decidable (ValidSig s) := by
  unfold ValidSig
  infer_instance

private lemma valid_iff_validSig {m : ℕ} (w : Fin m → Fin 5) :
    Valid w ↔ ValidSig (sig w) := by
  constructor
  · intro hw r hr
    have hpos : 0 < count w r := by
      by_contra h
      have h0 : count w r = 0 := by omega
      apply hr
      ext
      simp [sig, h0]
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hi
    obtain ⟨j, k, hji, hki, hjk, hsum⟩ := hw i
    refine ⟨w j, w k, by rw [hsum, hi.2], ?_⟩
    by_cases hab : w j = w k
    · simp only [hab, ↓reduceIte]
      by_cases har : w k = r
      · simp only [har, ↓reduceIte]
        have hsub : ({i, j, k} : Finset (Fin m)) ⊆ Finset.univ.filter (fun x => w x = r) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hx with rfl | rfl | rfl
          · exact hi.2
          · rw [hab, har]
          · exact har
        have hcard : ({i, j, k} : Finset (Fin m)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hjk]
          simp [Ne.symm hji, Ne.symm hki]
        have hle : 3 ≤ count w r := by rw [← hcard]; exact Finset.card_le_card hsub
        simp only [sig, Fin.val_mk]; omega
      · simp only [har, ↓reduceIte]
        have hsub : ({j, k} : Finset (Fin m)) ⊆ Finset.univ.filter (fun x => w x = w k) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hx with rfl | rfl
          · exact hab
          · rfl
        have hle : 2 ≤ count w (w k) := by
          rw [← Finset.card_pair hjk]; exact Finset.card_le_card hsub
        simp only [sig, Fin.val_mk]; omega
    · simp only [hab, ↓reduceIte]
      constructor
      · by_cases har : w j = r
        · simp only [har, ↓reduceIte]
          have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ.filter (fun x => w x = r) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hx with rfl | rfl
            · exact hi.2
            · exact har
          have hle : 2 ≤ count w r := by
            rw [← Finset.card_pair (Ne.symm hji)]; exact Finset.card_le_card hsub
          simp only [sig, Fin.val_mk]; omega
        · simp only [har, ↓reduceIte]
          have hle : 1 ≤ count w (w j) := Finset.card_pos.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          simp only [sig, Fin.val_mk]; omega
      · by_cases hbr : w k = r
        · simp only [hbr, ↓reduceIte]
          have hsub : ({i, k} : Finset (Fin m)) ⊆ Finset.univ.filter (fun x => w x = r) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hx with rfl | rfl
            · exact hi.2
            · exact hbr
          have hle : 2 ≤ count w r := by
            rw [← Finset.card_pair (Ne.symm hki)]; exact Finset.card_le_card hsub
          simp only [sig, Fin.val_mk]; omega
        · simp only [hbr, ↓reduceIte]
          have hle : 1 ≤ count w (w k) := Finset.card_pos.mpr
            ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          simp only [sig, Fin.val_mk]; omega
  · intro hs i
    have hpos : 0 < count w (w i) := Finset.card_pos.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hne : sig w (w i) ≠ 0 := by
      intro h0
      have := congrArg Fin.val h0
      simp only [sig, Fin.val_mk, Fin.val_zero] at this
      omega
    obtain ⟨a, b, hab_sum, hcond⟩ := hs (w i) hne
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte] at hcond
      by_cases har : a = w i
      · rw [har] at hcond
        simp only [↓reduceIte, sig, Fin.val_mk] at hcond
        have h3 : 3 ≤ count w (w i) := by omega
        have hi_mem : i ∈ Finset.univ.filter (fun x => w x = w i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hcard : 1 < ((Finset.univ.filter (fun x => w x = w i)).erase i).card := by
          rw [Finset.card_erase_of_mem hi_mem]; change 1 < count w (w i) - 1; omega
        obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp hcard
        rw [Finset.mem_erase, Finset.mem_filter] at hj hk
        exact ⟨j, k, hj.1, hk.1, hjk,
          calc w j + w k = a + a := by rw [hj.2.2, hk.2.2, har]
            _ = w i := hab_sum⟩
      · simp only [har, ↓reduceIte, sig, Fin.val_mk] at hcond
        have h2 : 1 < count w a := by omega
        obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp h2
        rw [Finset.mem_filter] at hj hk
        have hji : j ≠ i := fun h => har (by rw [← hj.2, h])
        have hki : k ≠ i := fun h => har (by rw [← hk.2, h])
        exact ⟨j, k, hji, hki, hjk, by rw [hj.2, hk.2]; exact hab_sum⟩
    · simp only [hab, ↓reduceIte, sig, Fin.val_mk] at hcond
      have hj_ex : ∃ j, j ≠ i ∧ w j = a := by
        by_cases har : a = w i
        · simp only [har, ↓reduceIte] at hcond
          have hi_mem : i ∈ Finset.univ.filter (fun x => w x = w i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          have hpos' : 0 < ((Finset.univ.filter (fun x => w x = w i)).erase i).card := by
            rw [Finset.card_erase_of_mem hi_mem]; change 0 < count w (w i) - 1; omega
          obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos'
          rw [Finset.mem_erase, Finset.mem_filter] at hj
          exact ⟨j, hj.1, by rw [hj.2.2, har]⟩
        · simp only [har, ↓reduceIte] at hcond
          have hpos' : 0 < count w a := by omega
          obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos'
          rw [Finset.mem_filter] at hj
          exact ⟨j, fun h => har (by rw [← hj.2, h]), hj.2⟩
      have hk_ex : ∃ k, k ≠ i ∧ w k = b := by
        by_cases hbr : b = w i
        · simp only [hbr, ↓reduceIte] at hcond
          have hi_mem : i ∈ Finset.univ.filter (fun x => w x = w i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          have hpos' : 0 < ((Finset.univ.filter (fun x => w x = w i)).erase i).card := by
            rw [Finset.card_erase_of_mem hi_mem]; change 0 < count w (w i) - 1; omega
          obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos'
          rw [Finset.mem_erase, Finset.mem_filter] at hk
          exact ⟨k, hk.1, by rw [hk.2.2, hbr]⟩
        · simp only [hbr, ↓reduceIte] at hcond
          have hpos' : 0 < count w b := by omega
          obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos'
          rw [Finset.mem_filter] at hk
          exact ⟨k, fun h => hbr (by rw [← hk.2, h]), hk.2⟩
      obtain ⟨j, hji, hwj⟩ := hj_ex
      obtain ⟨k, hki, hwk⟩ := hk_ex
      have hjk : j ≠ k := fun h => hab (by rw [← hwj, ← hwk, h])
      exact ⟨j, k, hji, hki, hjk, by rw [hwj, hwk]; exact hab_sum⟩

private def U (s : Fin 5 → Fin 4) : Finset (Fin 5) :=
  Finset.univ.filter (fun r => s r = 3)

private def F (s : Fin 5 → Fin 4) : Finset (Fin 5) :=
  Finset.univ.filter (fun r => s r ≠ 3)

private def fixedSum (s : Fin 5 → Fin 4) : ℕ :=
  ∑ r ∈ F s, (s r : ℕ)

private def fixedFact (s : Fin 5 → Fin 4) : ℕ :=
  ∏ r ∈ F s, (s r : ℕ).factorial

private def numerSig (u k m : ℕ) : ℕ :=
  if u = 0 then
    if m = k then m.factorial else 0
  else if u = 1 then
    if k + 3 ≤ m then m.descFactorial k else 0
  else if u = 2 then
    if k + 6 ≤ m then
      m.descFactorial k * ∑ j ∈ Finset.Icc 3 (m - k - 3), (m - k).choose j
    else 0
  else 0

private lemma sig_eq_iff {m : ℕ} (w : Fin m → Fin 5) (s : Fin 5 → Fin 4) :
    sig w = s ↔ (∀ r ∈ F s, count w r = (s r : ℕ)) ∧ (∀ r ∈ U s, 3 ≤ count w r) := by
  constructor
  · intro h
    constructor
    · intro r hr
      rw [F, Finset.mem_filter] at hr
      have hval := congrArg (fun f => (f r : ℕ)) h
      simp only [sig, Fin.val_mk] at hval
      have hne : (s r : ℕ) ≠ 3 := fun heq => hr.2 (Fin.ext heq)
      omega
    · intro r hr
      rw [U, Finset.mem_filter] at hr
      have hval := congrArg (fun f => (f r : ℕ)) h
      simp only [sig, Fin.val_mk] at hval
      have heq : (s r : ℕ) = 3 := congrArg Fin.val hr.2
      omega
  · rintro ⟨hF, hU⟩
    funext r
    apply Fin.ext
    simp only [sig, Fin.val_mk]
    by_cases hr : s r = 3
    · have h3 := hU r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
      have heq : (s r : ℕ) = 3 := congrArg Fin.val hr
      omega
    · have hlt : (s r : ℕ) < 3 := by
        have := (s r).isLt
        have : (s r : ℕ) ≠ 3 := fun heq => hr (Fin.ext heq)
        omega
      have hc := hF r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
      omega

private lemma descFactorial_mul_factorial (m k : ℕ) (hk : k ≤ m) :
    m.descFactorial k * (m - k).factorial = m.factorial := by
  rw [mul_comm]
  exact Nat.factorial_mul_descFactorial hk

private lemma fiberCard_mul_fixedFact (m : ℕ) (s : Fin 5 → Fin 4) (hU : (U s).card ≤ 2) :
    (Finset.univ.filter (fun w : Fin m → Fin 5 => sig w = s)).card * fixedFact s =
      numerSig (U s).card (fixedSum s) m := by
  have hUF_disj : Disjoint (F s) (U s) := by
    rw [Finset.disjoint_left]
    intro r hrF hrU
    rw [F, Finset.mem_filter] at hrF
    rw [U, Finset.mem_filter] at hrU
    exact hrF.2 hrU.2
  have hUF_union : F s ∪ U s = Finset.univ := by
    ext r
    simp only [F, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ne_or_eq (s r) 3
  have hU_cases : (U s).card = 0 ∨ (U s).card = 1 ∨ (U s).card = 2 := by omega
  rcases hU_cases with h0 | h1 | h2
  · simp only [numerSig, h0, ↓reduceIte]
    have hUempty : U s = ∅ := Finset.card_eq_zero.mp h0
    have hFuniv : F s = Finset.univ := by rw [← hUF_union, hUempty, Finset.union_empty]
    by_cases hm : m = fixedSum s
    · simp only [hm, ↓reduceIte]
      have heq : Finset.univ.filter (fun w : Fin m → Fin 5 => sig w = s) =
          exactWords m (fun r => (s r : ℕ)) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, exactWords, sig_eq_iff,
          hFuniv, hUempty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true,
          true_implies]
      rw [heq, fixedFact, hFuniv, ← hm]
      exact card_exactWords m (fun r => (s r : ℕ)) (by rw [hm, fixedSum, hFuniv])
    · simp only [hm, ↓reduceIte]
      have hempty : Finset.univ.filter (fun w : Fin m → Fin 5 => sig w = s) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [Finset.mem_filter] at hw
        have hF := ((sig_eq_iff w s).mp hw.2).1
        have hsum : ∑ r : Fin 5, count w r = fixedSum s := by
          rw [fixedSum, hFuniv]
          exact Finset.sum_congr rfl fun r _ => hF r (by rw [hFuniv]; exact Finset.mem_univ r)
        rw [sum_count] at hsum
        exact hm hsum
      rw [hempty, Finset.card_empty, zero_mul]
  · simp only [numerSig, h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    have hFer : F s = Finset.univ.erase u := by
      ext r
      have : r ∈ F s ∪ U s := by rw [hUF_union]; exact Finset.mem_univ r
      rw [Finset.mem_union, hu, Finset.mem_singleton] at this
      constructor
      · intro hrF
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ r⟩
        intro hru; subst hru
        exact Finset.disjoint_left.mp hUF_disj hrF (by rw [hu]; exact Finset.mem_singleton_self r)
      · intro hre
        have hne := Finset.ne_of_mem_erase hre
        exact this.resolve_right hne
    by_cases hm : fixedSum s + 3 ≤ m
    · simp only [hm, ↓reduceIte]
      set c : Fin 5 → ℕ := fun r => if r = u then m - fixedSum s else (s r : ℕ)
      have heq : Finset.univ.filter (fun w : Fin m → Fin 5 => sig w = s) = exactWords m c := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, exactWords, sig_eq_iff,
          hFer, hu, Finset.mem_singleton, forall_eq]
        constructor
        · rintro ⟨hF, hU⟩ r
          by_cases hru : r = u
          · subst hru
            simp only [c, ↓reduceIte]
            have htot := sum_count w
            rw [← Finset.add_sum_erase Finset.univ (count w) (Finset.mem_univ r)] at htot
            have hsumF : ∑ x ∈ Finset.univ.erase r, count w x = fixedSum s := by
              rw [fixedSum, hFer]
              exact Finset.sum_congr rfl fun x hx => hF x hx
            omega
          · simp only [c, hru, ↓reduceIte]
            exact hF r (Finset.mem_erase.mpr ⟨hru, Finset.mem_univ r⟩)
        · intro hc
          refine ⟨fun r hr => ?_, ?_⟩
          · have hru := Finset.ne_of_mem_erase hr
            simpa [c, hru] using hc r
          · have hcu := hc u
            simp only [c, ↓reduceIte] at hcu
            omega
      have hsumc : ∑ r : Fin 5, c r = m := by
        rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ u)]
        have hsumF : ∑ r ∈ Finset.univ.erase u, c r = fixedSum s := by
          rw [fixedSum, hFer]
          refine Finset.sum_congr rfl fun r hr => ?_
          simp [c, Finset.ne_of_mem_erase hr]
        simp only [c, ↓reduceIte, hsumF]
        omega
      have hprodc : ∏ r : Fin 5, (c r).factorial = (m - fixedSum s).factorial * fixedFact s := by
        rw [← Finset.mul_prod_erase Finset.univ (fun r => (c r).factorial) (Finset.mem_univ u)]
        have hprodF : ∏ r ∈ Finset.univ.erase u, (c r).factorial = fixedFact s := by
          rw [fixedFact, hFer]
          refine Finset.prod_congr rfl fun r hr => ?_
          simp [c, Finset.ne_of_mem_erase hr]
        simp only [c, ↓reduceIte, hprodF]
      have hcard := card_exactWords m c hsumc
      rw [← heq, hprodc] at hcard
      have hpos : 0 < (m - fixedSum s).factorial := Nat.factorial_pos _
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc
        (Finset.univ.filter (fun w : Fin m → Fin 5 => sig w = s)).card * fixedFact s *
            (m - fixedSum s).factorial
          = (Finset.univ.filter (fun w : Fin m → Fin 5 => sig w = s)).card *
              ((m - fixedSum s).factorial * fixedFact s) := by ring
        _ = m.factorial := hcard
        _ = m.descFactorial (fixedSum s) * (m - fixedSum s).factorial :=
            (descFactorial_mul_factorial m (fixedSum s) (by omega)).symm
    · simp only [hm, ↓reduceIte]
      have hempty : Finset.univ.filter (fun w : Fin m → Fin 5 => sig w = s) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [Finset.mem_filter] at hw
        obtain ⟨hF, hU⟩ := (sig_eq_iff w s).mp hw.2
        have htot := sum_count w
        rw [← Finset.add_sum_erase Finset.univ (count w) (Finset.mem_univ u)] at htot
        have hsumF : ∑ r ∈ Finset.univ.erase u, count w r = fixedSum s := by
          rw [fixedSum, hFer]
          exact Finset.sum_congr rfl fun r hr => hF r (by rw [hFer]; exact hr)
        have h3 : 3 ≤ count w u := hU u (by rw [hu]; exact Finset.mem_singleton_self u)
        omega
      rw [hempty, Finset.card_empty, zero_mul]
  · simp only [numerSig, h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp h2
    have hFer : F s = (Finset.univ.erase u).erase v := by
      ext r
      have : r ∈ F s ∪ U s := by rw [hUF_union]; exact Finset.mem_univ r
      rw [Finset.mem_union, huv_eq, Finset.mem_insert, Finset.mem_singleton] at this
      constructor
      · intro hrF
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ r⟩⟩
        · intro hrv; subst hrv
          exact Finset.disjoint_left.mp hUF_disj hrF
            (by rw [huv_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · intro hru; subst hru
          exact Finset.disjoint_left.mp hUF_disj hrF
            (by rw [huv_eq]; exact Finset.mem_insert_self _ _)
      · intro hre
        rw [Finset.mem_erase, Finset.mem_erase] at hre
        rcases this with hrF | rfl | rfl
        · exact hrF
        · exact absurd rfl hre.2.1
        · exact absurd rfl hre.1
    by_cases hm : fixedSum s + 6 ≤ m
    · simp only [hm, ↓reduceIte]
      set rem := m - fixedSum s
      have hpart : (Finset.univ.filter (fun w : Fin m → Fin 5 => sig w = s)).card =
          ∑ k ∈ Finset.Icc 3 (rem - 3),
            ((Finset.univ.filter (fun w : Fin m → Fin 5 => sig w = s)).filter
              (fun w => count w u = k)).card := by
        refine Finset.card_eq_sum_card_fiberwise (f := fun w : Fin m → Fin 5 => count w u) ?_
        intro w hw
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        obtain ⟨hF, hU⟩ := (sig_eq_iff w s).mp hw
        have htot := sum_count w
        have htot2 : count w u + count w v + ∑ r ∈ F s, count w r = m := by
          rw [← Finset.add_sum_erase Finset.univ (count w) (Finset.mem_univ u)] at htot
          have hv_mem : v ∈ Finset.univ.erase u :=
            Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
          rw [← Finset.add_sum_erase (Finset.univ.erase u) (count w) hv_mem, ← hFer] at htot
          omega
        have hsumF : ∑ r ∈ F s, count w r = fixedSum s :=
          Finset.sum_congr rfl fun r hr => hF r hr
        have hu3 : 3 ≤ count w u := hU u (by rw [huv_eq]; exact Finset.mem_insert_self _ _)
        have hv3 : 3 ≤ count w v :=
          hU v (by rw [huv_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rw [Finset.mem_Icc]
        omega
      rw [hpart, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      set c : Fin 5 → ℕ := fun r =>
        if r = u then k else if r = v then rem - k else (s r : ℕ)
      have heq : (Finset.univ.filter (fun w : Fin m → Fin 5 => sig w = s)).filter
          (fun w => count w u = k) = exactWords m c := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, exactWords, sig_eq_iff]
        constructor
        · rintro ⟨⟨hF, hU⟩, hku⟩ r
          by_cases hru : r = u
          · subst hru; simp [c, hku]
          · by_cases hrv : r = v
            · subst hrv
              simp only [c, Ne.symm huv, ↓reduceIte]
              have htot := sum_count w
              rw [← Finset.add_sum_erase Finset.univ (count w) (Finset.mem_univ u)] at htot
              have hv_mem : r ∈ Finset.univ.erase u :=
                Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ r⟩
              rw [← Finset.add_sum_erase (Finset.univ.erase u) (count w) hv_mem, ← hFer] at htot
              have hsumF : ∑ x ∈ F s, count w x = fixedSum s :=
                Finset.sum_congr rfl fun x hx => hF x hx
              omega
            · simp only [c, hru, hrv, ↓reduceIte]
              exact hF r (by rw [hFer]; exact Finset.mem_erase.mpr ⟨hrv, Finset.mem_erase.mpr ⟨hru, Finset.mem_univ r⟩⟩)
        · intro hc
          refine ⟨⟨fun r hr => ?_, fun r hr => ?_⟩, ?_⟩
          · rw [hFer, Finset.mem_erase, Finset.mem_erase] at hr
            simpa [c, hr.1, hr.2.1] using hc r
          · rw [huv_eq, Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with hru | hrv
            · rw [hru]; have := hc u; simp only [c, ↓reduceIte] at this; omega
            · rw [hrv]; have := hc v; simp only [c, Ne.symm huv, ↓reduceIte] at this; omega
          · simpa [c] using hc u
      have hsumc : ∑ r : Fin 5, c r = m := by
        rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ u)]
        have hv_mem : v ∈ Finset.univ.erase u :=
          Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase u) c hv_mem, ← hFer]
        have hsumF : ∑ r ∈ F s, c r = fixedSum s := by
          rw [fixedSum]
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [hFer, Finset.mem_erase, Finset.mem_erase] at hr
          simp [c, hr.1, hr.2.1]
        simp only [c, ↓reduceIte, Ne.symm huv, hsumF]
        omega
      have hprodc : ∏ r : Fin 5, (c r).factorial =
          k.factorial * (rem - k).factorial * fixedFact s := by
        rw [← Finset.mul_prod_erase Finset.univ (fun r => (c r).factorial) (Finset.mem_univ u)]
        have hv_mem : v ∈ Finset.univ.erase u :=
          Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase u) (fun r => (c r).factorial) hv_mem, ← hFer]
        have hprodF : ∏ r ∈ F s, (c r).factorial = fixedFact s := by
          rw [fixedFact]
          refine Finset.prod_congr rfl fun r hr => ?_
          rw [hFer, Finset.mem_erase, Finset.mem_erase] at hr
          simp [c, hr.1, hr.2.1]
        simp only [c, ↓reduceIte, Ne.symm huv, hprodF, mul_assoc]
      have hcard := card_exactWords m c hsumc
      rw [← heq, hprodc] at hcard
      have hpos : 0 < k.factorial * (rem - k).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hpos
      have hchoose : rem.choose k * (k.factorial * (rem - k).factorial) = rem.factorial := by
        rw [← mul_assoc]
        exact Nat.choose_mul_factorial_mul_factorial (by omega)
      calc
        ((Finset.univ.filter (fun w : Fin m → Fin 5 => sig w = s)).filter
            (fun w => count w u = k)).card * fixedFact s * (k.factorial * (rem - k).factorial)
          = ((Finset.univ.filter (fun w : Fin m → Fin 5 => sig w = s)).filter
              (fun w => count w u = k)).card * (k.factorial * (rem - k).factorial * fixedFact s) := by
            ring
        _ = m.factorial := hcard
        _ = m.descFactorial (fixedSum s) * rem.factorial :=
            (descFactorial_mul_factorial m (fixedSum s) (by omega)).symm
        _ = m.descFactorial (fixedSum s) * (rem.choose k * (k.factorial * (rem - k).factorial)) := by
            rw [hchoose]
        _ = m.descFactorial (fixedSum s) * rem.choose k * (k.factorial * (rem - k).factorial) := by
            ring
    · simp only [hm, ↓reduceIte]
      have hempty : Finset.univ.filter (fun w : Fin m → Fin 5 => sig w = s) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [Finset.mem_filter] at hw
        obtain ⟨hF, hU⟩ := (sig_eq_iff w s).mp hw.2
        have htot := sum_count w
        rw [← Finset.add_sum_erase Finset.univ (count w) (Finset.mem_univ u)] at htot
        have hv_mem : v ∈ Finset.univ.erase u :=
          Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase u) (count w) hv_mem, ← hFer] at htot
        have hsumF : ∑ r ∈ F s, count w r = fixedSum s :=
          Finset.sum_congr rfl fun r hr => hF r hr
        have hu3 : 3 ≤ count w u := hU u (by rw [huv_eq]; exact Finset.mem_insert_self _ _)
        have hv3 : 3 ≤ count w v :=
          hU v (by rw [huv_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        omega
      rw [hempty, Finset.card_empty, zero_mul]

private def toFun5 (t : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 5 → Fin 4 :=
  ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2]

private def equiv5 : (Fin 5 → Fin 4) ≃ Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 where
  toFun s := (s 0, s 1, s 2, s 3, s 4)
  invFun := toFun5
  left_inv s := by
    funext i
    fin_cases i <;> rfl
  right_inv := fun ⟨_, _, _, _, _⟩ => rfl

/-! Pure boolean/arithmetic versions for fast kernel evaluation over the 1024 signatures. -/

private def valid5b (c0 c1 c2 c3 c4 : Fin 4) : Bool :=
  let n0 := c0.val; let n1 := c1.val; let n2 := c2.val; let n3 := c3.val; let n4 := c4.val
  (n0 == 0 || decide (3 ≤ n0) || (decide (1 ≤ n1) && decide (1 ≤ n4)) ||
    (decide (1 ≤ n2) && decide (1 ≤ n3))) &&
  (n1 == 0 || (decide (1 ≤ n0) && decide (2 ≤ n1)) ||
    (decide (1 ≤ n2) && decide (1 ≤ n4)) || decide (2 ≤ n3)) &&
  (n2 == 0 || (decide (1 ≤ n0) && decide (2 ≤ n2)) ||
    decide (2 ≤ n1) || (decide (1 ≤ n3) && decide (1 ≤ n4))) &&
  (n3 == 0 || (decide (1 ≤ n0) && decide (2 ≤ n3)) ||
    (decide (1 ≤ n1) && decide (1 ≤ n2)) || decide (2 ≤ n4)) &&
  (n4 == 0 || (decide (1 ≤ n0) && decide (2 ≤ n4)) ||
    (decide (1 ≤ n1) && decide (1 ≤ n3)) || decide (2 ≤ n2))

private def uCard5b (c0 c1 c2 c3 c4 : Fin 4) : ℕ :=
  (if c0.val = 3 then 1 else 0) + (if c1.val = 3 then 1 else 0) +
  (if c2.val = 3 then 1 else 0) + (if c3.val = 3 then 1 else 0) +
  (if c4.val = 3 then 1 else 0)

private def fixedSum5b (c0 c1 c2 c3 c4 : Fin 4) : ℕ :=
  (if c0.val = 3 then 0 else c0.val) + (if c1.val = 3 then 0 else c1.val) +
  (if c2.val = 3 then 0 else c2.val) + (if c3.val = 3 then 0 else c3.val) +
  (if c4.val = 3 then 0 else c4.val)

private def scale5b (c0 c1 c2 c3 c4 : Fin 4) : ℕ :=
  (if c0.val = 2 then 1 else 2) * (if c1.val = 2 then 1 else 2) *
  (if c2.val = 2 then 1 else 2) * (if c3.val = 2 then 1 else 2) *
  (if c4.val = 2 then 1 else 2)

private lemma validSig_iff_valid5b (c0 c1 c2 c3 c4 : Fin 4) :
    ValidSig (toFun5 (c0, c1, c2, c3, c4)) ↔ valid5b c0 c1 c2 c3 c4 = true := by
  constructor
  · intro h
    simp only [valid5b, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases h0 : c0.val = 0
      · exact Or.inl (Or.inl (Or.inl h0))
      · obtain ⟨a, b, hab, hc⟩ := h 0 (fun heq => h0 (congrArg Fin.val heq))
        fin_cases a <;> fin_cases b <;>
          simp_all [toFun5] <;> omega
    · by_cases h1 : c1.val = 0
      · exact Or.inl (Or.inl (Or.inl h1))
      · obtain ⟨a, b, hab, hc⟩ := h 1 (fun heq => h1 (congrArg Fin.val heq))
        fin_cases a <;> fin_cases b <;>
          simp_all [toFun5] <;> omega
    · by_cases h2 : c2.val = 0
      · exact Or.inl (Or.inl (Or.inl h2))
      · obtain ⟨a, b, hab, hc⟩ := h 2 (fun heq => h2 (congrArg Fin.val heq))
        fin_cases a <;> fin_cases b <;>
          simp_all [toFun5] <;> omega
    · by_cases h3 : c3.val = 0
      · exact Or.inl (Or.inl (Or.inl h3))
      · obtain ⟨a, b, hab, hc⟩ := h 3 (fun heq => h3 (congrArg Fin.val heq))
        fin_cases a <;> fin_cases b <;>
          simp_all [toFun5] <;> omega
    · by_cases h4 : c4.val = 0
      · exact Or.inl (Or.inl (Or.inl h4))
      · obtain ⟨a, b, hab, hc⟩ := h 4 (fun heq => h4 (congrArg Fin.val heq))
        fin_cases a <;> fin_cases b <;>
          simp_all [toFun5] <;> omega
  · intro h r hr
    simp only [valid5b, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
    fin_cases r
    · have hne : c0.val ≠ 0 := fun hz => hr (Fin.ext hz)
      rcases h0 with ((hz | h30) | ⟨ha, hb⟩) | ⟨ha, hb⟩
      · exact absurd hz hne
      · exact ⟨0, 0, by decide, by simp [toFun5, h30]⟩
      · exact ⟨1, 4, by decide, by simp [toFun5, ha, hb]⟩
      · exact ⟨2, 3, by decide, by simp [toFun5, ha, hb]⟩
    · have hne : c1.val ≠ 0 := fun hz => hr (Fin.ext hz)
      rcases h1 with ((hz | ⟨ha, hb⟩) | ⟨ha, hb⟩) | h32
      · exact absurd hz hne
      · exact ⟨0, 1, by decide, by simp [toFun5, ha, hb]⟩
      · exact ⟨2, 4, by decide, by simp [toFun5, ha, hb]⟩
      · exact ⟨3, 3, by decide, by simp [toFun5, h32]⟩
    · have hne : c2.val ≠ 0 := fun hz => hr (Fin.ext hz)
      rcases h2 with ((hz | ⟨ha, hb⟩) | h12) | ⟨ha, hb⟩
      · exact absurd hz hne
      · exact ⟨0, 2, by decide, by simp [toFun5, ha, hb]⟩
      · exact ⟨1, 1, by decide, by simp [toFun5, h12]⟩
      · exact ⟨3, 4, by decide, by simp [toFun5, ha, hb]⟩
    · have hne : c3.val ≠ 0 := fun hz => hr (Fin.ext hz)
      rcases h3 with ((hz | ⟨ha, hb⟩) | ⟨ha, hb⟩) | h42
      · exact absurd hz hne
      · exact ⟨0, 3, by decide, by simp [toFun5, ha, hb]⟩
      · exact ⟨1, 2, by decide, by simp [toFun5, ha, hb]⟩
      · exact ⟨4, 4, by decide, by simp [toFun5, h42]⟩
    · have hne : c4.val ≠ 0 := fun hz => hr (Fin.ext hz)
      rcases h4 with ((hz | ⟨ha, hb⟩) | ⟨ha, hb⟩) | h22
      · exact absurd hz hne
      · exact ⟨0, 4, by decide, by simp [toFun5, ha, hb]⟩
      · exact ⟨1, 3, by decide, by simp [toFun5, ha, hb]⟩
      · exact ⟨2, 2, by decide, by simp [toFun5, h22]⟩

private lemma uCard_eq_uCard5b (c0 c1 c2 c3 c4 : Fin 4) :
    (U (toFun5 (c0, c1, c2, c3, c4))).card = uCard5b c0 c1 c2 c3 c4 := by
  unfold U uCard5b
  rw [Finset.card_filter, Fin.sum_univ_five]
  have h : ∀ x : Fin 4, (if x = 3 then 1 else 0) = (if x.val = 3 then 1 else 0) := by decide
  have h0 : (if toFun5 (c0, c1, c2, c3, c4) 0 = 3 then 1 else 0) = if c0.val = 3 then 1 else 0 := h c0
  have h1 : (if toFun5 (c0, c1, c2, c3, c4) 1 = 3 then 1 else 0) = if c1.val = 3 then 1 else 0 := h c1
  have h2 : (if toFun5 (c0, c1, c2, c3, c4) 2 = 3 then 1 else 0) = if c2.val = 3 then 1 else 0 := h c2
  have h3 : (if toFun5 (c0, c1, c2, c3, c4) 3 = 3 then 1 else 0) = if c3.val = 3 then 1 else 0 := h c3
  have h4 : (if toFun5 (c0, c1, c2, c3, c4) 4 = 3 then 1 else 0) = if c4.val = 3 then 1 else 0 := h c4
  rw [h0, h1, h2, h3, h4]

private lemma fixedSum_eq_fixedSum5b (c0 c1 c2 c3 c4 : Fin 4) :
    fixedSum (toFun5 (c0, c1, c2, c3, c4)) = fixedSum5b c0 c1 c2 c3 c4 := by
  unfold fixedSum F fixedSum5b
  rw [Finset.sum_filter, Fin.sum_univ_five]
  have h : ∀ x : Fin 4, (if x ≠ 3 then (x : ℕ) else 0) = (if x.val = 3 then 0 else x.val) := by
    decide
  have h0 : (if toFun5 (c0, c1, c2, c3, c4) 0 ≠ 3 then (toFun5 (c0, c1, c2, c3, c4) 0 : ℕ) else 0) =
      if c0.val = 3 then 0 else c0.val := h c0
  have h1 : (if toFun5 (c0, c1, c2, c3, c4) 1 ≠ 3 then (toFun5 (c0, c1, c2, c3, c4) 1 : ℕ) else 0) =
      if c1.val = 3 then 0 else c1.val := h c1
  have h2 : (if toFun5 (c0, c1, c2, c3, c4) 2 ≠ 3 then (toFun5 (c0, c1, c2, c3, c4) 2 : ℕ) else 0) =
      if c2.val = 3 then 0 else c2.val := h c2
  have h3 : (if toFun5 (c0, c1, c2, c3, c4) 3 ≠ 3 then (toFun5 (c0, c1, c2, c3, c4) 3 : ℕ) else 0) =
      if c3.val = 3 then 0 else c3.val := h c3
  have h4 : (if toFun5 (c0, c1, c2, c3, c4) 4 ≠ 3 then (toFun5 (c0, c1, c2, c3, c4) 4 : ℕ) else 0) =
      if c4.val = 3 then 0 else c4.val := h c4
  rw [h0, h1, h2, h3, h4]

private lemma scale5b_mul_fixedFact (c0 c1 c2 c3 c4 : Fin 4) :
    scale5b c0 c1 c2 c3 c4 * fixedFact (toFun5 (c0, c1, c2, c3, c4)) = 32 := by
  unfold fixedFact F
  rw [Finset.prod_filter, Fin.prod_univ_five]
  simp only [toFun5, scale5b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h : ∀ x : Fin 4,
      (if x.val = 2 then 1 else 2) * (if x ≠ 3 then (x : ℕ).factorial else 1) = 2 := by
    decide
  calc
    (if c0.val = 2 then 1 else 2) * (if c1.val = 2 then 1 else 2) *
        (if c2.val = 2 then 1 else 2) * (if c3.val = 2 then 1 else 2) *
        (if c4.val = 2 then 1 else 2) *
        ((if c0 ≠ 3 then c0.val.factorial else 1) *
         (if c1 ≠ 3 then c1.val.factorial else 1) *
         (if c2 ≠ 3 then c2.val.factorial else 1) *
         (if c3 ≠ 3 then c3.val.factorial else 1) *
         (if c4 ≠ 3 then c4.val.factorial else 1))
      = ((if c0.val = 2 then 1 else 2) * (if c0 ≠ 3 then c0.val.factorial else 1)) *
        ((if c1.val = 2 then 1 else 2) * (if c1 ≠ 3 then c1.val.factorial else 1)) *
        ((if c2.val = 2 then 1 else 2) * (if c2 ≠ 3 then c2.val.factorial else 1)) *
        ((if c3.val = 2 then 1 else 2) * (if c3 ≠ 3 then c3.val.factorial else 1)) *
        ((if c4.val = 2 then 1 else 2) * (if c4 ≠ 3 then c4.val.factorial else 1)) := by ring
    _ = 2 * 2 * 2 * 2 * 2 := by rw [h c0, h c1, h c2, h c3, h c4]
    _ = 32 := by norm_num

private def allFin4 (p : Fin 4 → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3

private lemma allFin4_spec {p : Fin 4 → Bool} (h : allFin4 p = true) :
    ∀ x : Fin 4, p x = true := by
  intro x
  simp only [allFin4, Bool.and_eq_true] at h
  fin_cases x <;> simp_all

private def bounds5b (a b c d e : Fin 4) : Bool :=
  valid5b a b c d e ||
    (let u := uCard5b a b c d e
     let k := fixedSum5b a b c d e
     decide (u ≤ 2) &&
     (u != 0 || decide (k ≤ 6)) &&
     (u != 1 || decide (k ≤ 4)) &&
     (u != 2 || decide (k ≤ 2)))

private lemma all_bounds5b :
    allFin4 (fun a => allFin4 (fun b => allFin4 (fun c => allFin4 (fun d =>
      allFin4 (fun e => bounds5b a b c d e))))) = true := rfl

private lemma invalid5b_bounds (a b c d e : Fin 4) (h : valid5b a b c d e = false) :
    uCard5b a b c d e ≤ 2 ∧
    (uCard5b a b c d e = 0 → fixedSum5b a b c d e ≤ 6) ∧
    (uCard5b a b c d e = 1 → fixedSum5b a b c d e ≤ 4) ∧
    (uCard5b a b c d e = 2 → fixedSum5b a b c d e ≤ 2) := by
  have hb := allFin4_spec (allFin4_spec (allFin4_spec (allFin4_spec (allFin4_spec
    all_bounds5b a) b) c) d) e
  simp only [bounds5b, h, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, decide_eq_true_eq] at hb
  omega

private def sumFin4 {α : Type*} [Add α] (f : Fin 4 → α) : α :=
  f 0 + f 1 + f 2 + f 3

private lemma sum_eq_sumFin4 {α : Type*} [AddCommMonoid α] (f : Fin 4 → α) :
    ∑ x : Fin 4, f x = sumFin4 f := by
  simp [Fin.sum_univ_four, sumFin4, add_assoc]

private def invalidCard (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin m → Fin 5 => ¬ Valid w)).card

private lemma a_add_invalidCard (n : ℕ) :
    a n + invalidCard (n + 2) = 5 ^ (n + 2) := by
  unfold a invalidCard
  rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

private lemma thirtytwo_mul_invalidCard (m : ℕ) :
    32 * invalidCard m =
      sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
        if valid5b a b c d e = false then
          scale5b a b c d e * numerSig (uCard5b a b c d e) (fixedSum5b a b c d e) m
        else 0 := by
  have h1 : invalidCard m =
      ∑ s ∈ Finset.univ.filter (fun s : Fin 5 → Fin 4 => ¬ ValidSig s),
        (Finset.univ.filter (fun w : Fin m → Fin 5 => sig w = s)).card := by
    unfold invalidCard
    have hfilt : Finset.univ.filter (fun w : Fin m → Fin 5 => ¬ Valid w) =
        Finset.univ.filter (fun w : Fin m → Fin 5 => ¬ ValidSig (sig w)) := by
      ext w; simp [valid_iff_validSig]
    rw [hfilt]
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun w : Fin m → Fin 5 => ¬ ValidSig (sig w)))
      (t := Finset.univ.filter (fun s : Fin 5 → Fin 4 => ¬ ValidSig s))
      (f := sig) (fun w hw => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact hw)
    rw [hpart]
    refine Finset.sum_congr rfl fun s hs => ?_
    congr 1
    ext w
    rw [Finset.mem_filter] at hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h]; exact hs.2, h⟩
  rw [h1, Finset.mul_sum, Finset.sum_filter]
  rw [← Equiv.sum_comp equiv5.symm]
  simp_rw [Fintype.sum_prod_type]
  have hterm : ∀ a b c d e : Fin 4,
      (if ¬ ValidSig (equiv5.symm (a, b, c, d, e)) then
        32 * (Finset.univ.filter (fun w : Fin m → Fin 5 => sig w = equiv5.symm (a, b, c, d, e))).card
      else 0) =
      (if valid5b a b c d e = false then
        scale5b a b c d e * numerSig (uCard5b a b c d e) (fixedSum5b a b c d e) m
      else 0) := by
    intro a b c d e
    change (if ¬ ValidSig (toFun5 (a, b, c, d, e)) then
        32 * (Finset.univ.filter (fun w : Fin m → Fin 5 => sig w = toFun5 (a, b, c, d, e))).card
      else 0) = _
    cases hv : valid5b a b c d e
    · have hnv : ¬ ValidSig (toFun5 (a, b, c, d, e)) := by
        rw [validSig_iff_valid5b, hv]; decide
      simp only [hnv, not_false_eq_true, ↓reduceIte]
      have hU : (U (toFun5 (a, b, c, d, e))).card ≤ 2 := by
        rw [uCard_eq_uCard5b]; exact (invalid5b_bounds a b c d e hv).1
      calc
        32 * (Finset.univ.filter (fun w : Fin m → Fin 5 => sig w = toFun5 (a, b, c, d, e))).card
          = scale5b a b c d e *
              ((Finset.univ.filter (fun w : Fin m → Fin 5 => sig w = toFun5 (a, b, c, d, e))).card *
                fixedFact (toFun5 (a, b, c, d, e))) := by
            rw [← scale5b_mul_fixedFact a b c d e]; ring
        _ = scale5b a b c d e *
              numerSig (U (toFun5 (a, b, c, d, e))).card (fixedSum (toFun5 (a, b, c, d, e))) m := by
            rw [fiberCard_mul_fixedFact m _ hU]
        _ = scale5b a b c d e * numerSig (uCard5b a b c d e) (fixedSum5b a b c d e) m := by
            rw [uCard_eq_uCard5b, fixedSum_eq_fixedSum5b]
    · have hv' : ValidSig (toFun5 (a, b, c, d, e)) := (validSig_iff_valid5b _ _ _ _ _).mpr hv
      simp [hv']
  simp_rw [hterm, sum_eq_sumFin4]

private lemma sum_Icc_choose (rem : ℕ) (hrem : 5 ≤ rem) :
    (∑ k ∈ Finset.Icc 3 (rem - 3), rem.choose k : ℤ) =
      (2 : ℤ) ^ rem - 2 - 2 * (rem : ℤ) - (rem : ℤ) * ((rem : ℤ) - 1) := by
  have hsum : ∑ k ∈ Finset.range (rem + 1), rem.choose k = 2 ^ rem := Nat.sum_range_choose rem
  have hsplit : Finset.range (rem + 1) =
      ({0, 1, 2, rem - 2, rem - 1, rem} : Finset ℕ) ∪ Finset.Icc 3 (rem - 3) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc]
    omega
  have hdisj : Disjoint ({0, 1, 2, rem - 2, rem - 1, rem} : Finset ℕ) (Finset.Icc 3 (rem - 3)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
    rw [Finset.mem_Icc] at hk2
    omega
  rw [hsplit, Finset.sum_union hdisj] at hsum
  have h6 : ∑ k ∈ ({0, 1, 2, rem - 2, rem - 1, rem} : Finset ℕ), rem.choose k =
      rem.choose 0 + rem.choose 1 + rem.choose 2 +
      rem.choose (rem - 2) + rem.choose (rem - 1) + rem.choose rem := by
    repeat rw [Finset.sum_insert (by simp; omega)]
    rw [Finset.sum_singleton]
    ring
  rw [h6] at hsum
  have hc0 : rem.choose 0 = 1 := Nat.choose_zero_right rem
  have hc1 : rem.choose 1 = rem := Nat.choose_one_right rem
  have hcr : rem.choose rem = 1 := Nat.choose_self rem
  have hcr1 : rem.choose (rem - 1) = rem := by
    rw [Nat.choose_symm (by omega : 1 ≤ rem), Nat.choose_one_right]
  have hcr2 : rem.choose (rem - 2) = rem.choose 2 :=
    Nat.choose_symm (by omega : 2 ≤ rem)
  have hc2 : 2 * rem.choose 2 = rem * (rem - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self rem).two_dvd
  rw [hc0, hc1, hcr, hcr1, hcr2] at hsum
  have hsumZ : ((2 + 2 * rem + rem * (rem - 1) + ∑ k ∈ Finset.Icc 3 (rem - 3), rem.choose k : ℕ) : ℤ) =
      ((2 ^ rem : ℕ) : ℤ) := by
    exact_mod_cast (by omega : 2 + 2 * rem + rem * (rem - 1) +
      ∑ k ∈ Finset.Icc 3 (rem - 3), rem.choose k = 2 ^ rem)
  push_cast at hsumZ
  have hsub : ((rem - 1 : ℕ) : ℤ) = (rem : ℤ) - 1 := Nat.cast_sub (by omega)
  rw [hsub] at hsumZ
  linarith

private def polyC0 (a b c d e : Fin 4) : ℤ :=
  if valid5b a b c d e = false then
    let u := uCard5b a b c d e
    let k := fixedSum5b a b c d e
    let sc : ℤ := (scale5b a b c d e : ℤ)
    if u = 1 then
      if k = 0 then 4 * sc else 0
    else if u = 2 then
      if k = 0 then -8 * sc else 0
    else 0
  else 0

private def polyC1 (a b c d e : Fin 4) : ℤ :=
  if valid5b a b c d e = false then
    let u := uCard5b a b c d e
    let k := fixedSum5b a b c d e
    let sc : ℤ := (scale5b a b c d e : ℤ)
    if u = 1 then
      if k = 1 then 4 * sc
      else if k = 2 then -4 * sc
      else if k = 3 then 8 * sc
      else if k = 4 then -24 * sc
      else 0
    else if u = 2 then
      if k = 0 then -4 * sc
      else if k = 1 then -8 * sc
      else if k = 2 then 16 * sc
      else 0
    else 0
  else 0

private def polyC2 (a b c d e : Fin 4) : ℤ :=
  if valid5b a b c d e = false then
    let u := uCard5b a b c d e
    let k := fixedSum5b a b c d e
    let sc : ℤ := (scale5b a b c d e : ℤ)
    if u = 1 then
      if k = 2 then 4 * sc
      else if k = 3 then -12 * sc
      else if k = 4 then 44 * sc
      else 0
    else if u = 2 then
      if k = 0 then -4 * sc
      else if k = 1 then 4 * sc
      else if k = 2 then -28 * sc
      else 0
    else 0
  else 0

private def polyC3 (a b c d e : Fin 4) : ℤ :=
  if valid5b a b c d e = false then
    let u := uCard5b a b c d e
    let k := fixedSum5b a b c d e
    let sc : ℤ := (scale5b a b c d e : ℤ)
    if u = 1 then
      if k = 3 then 4 * sc
      else if k = 4 then -24 * sc
      else 0
    else if u = 2 then
      if k = 1 then -4 * sc
      else if k = 2 then 16 * sc
      else 0
    else 0
  else 0

private def polyC4 (a b c d e : Fin 4) : ℤ :=
  if valid5b a b c d e = false then
    let u := uCard5b a b c d e
    let k := fixedSum5b a b c d e
    let sc : ℤ := (scale5b a b c d e : ℤ)
    if u = 1 then
      if k = 4 then 4 * sc else 0
    else if u = 2 then
      if k = 2 then -4 * sc else 0
    else 0
  else 0

private def polyD0 (a b c d e : Fin 4) : ℤ :=
  if valid5b a b c d e = false then
    let u := uCard5b a b c d e
    let k := fixedSum5b a b c d e
    let sc : ℤ := (scale5b a b c d e : ℤ)
    if u = 2 then
      if k = 0 then 4 * sc else 0
    else 0
  else 0

private def polyD1 (a b c d e : Fin 4) : ℤ :=
  if valid5b a b c d e = false then
    let u := uCard5b a b c d e
    let k := fixedSum5b a b c d e
    let sc : ℤ := (scale5b a b c d e : ℤ)
    if u = 2 then
      if k = 1 then 2 * sc
      else if k = 2 then -sc
      else 0
    else 0
  else 0

private def polyD2 (a b c d e : Fin 4) : ℤ :=
  if valid5b a b c d e = false then
    let u := uCard5b a b c d e
    let k := fixedSum5b a b c d e
    let sc : ℤ := (scale5b a b c d e : ℤ)
    if u = 2 then
      if k = 2 then sc else 0
    else 0
  else 0

private lemma term_eq_poly (a b c d e : Fin 4) (m : ℕ) (hm : 7 ≤ m) :
    (4 : ℤ) * ((if valid5b a b c d e = false then
        scale5b a b c d e * numerSig (uCard5b a b c d e) (fixedSum5b a b c d e) m
      else 0 : ℕ) : ℤ) =
      polyC0 a b c d e +
      polyC1 a b c d e * (m : ℤ) +
      polyC2 a b c d e * (m : ℤ) ^ 2 +
      polyC3 a b c d e * (m : ℤ) ^ 3 +
      polyC4 a b c d e * (m : ℤ) ^ 4 +
      (polyD0 a b c d e + polyD1 a b c d e * (m : ℤ) +
        polyD2 a b c d e * (m : ℤ) ^ 2) * (2 : ℤ) ^ m := by
  cases hv : valid5b a b c d e
  · have hB := invalid5b_bounds a b c d e hv
    simp only [polyC0, polyC1, polyC2, polyC3, polyC4, polyD0, polyD1, polyD2, hv, ↓reduceIte,
      Nat.cast_mul]
    set u := uCard5b a b c d e
    set k := fixedSum5b a b c d e
    set sc := scale5b a b c d e
    have hu_cases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    rcases hu_cases with hu0 | hu1 | hu2
    · have hk6 := hB.2.1 hu0
      have hne : m ≠ k := by omega
      simp [numerSig, hu0, hne]
    · have hk4 := hB.2.2.1 hu1
      have hge : k + 3 ≤ m := by omega
      simp only [numerSig, hu1, show (1 : ℕ) ≠ 0 by decide, hge, ↓reduceIte]
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk_cases with hk | hk | hk | hk | hk
      · simp [hk]
      · simp [hk]; ring
      · simp only [hk, Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero,
          show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        have hsub : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Nat.cast_sub (by omega)
        push_cast; rw [hsub]; ring
      · simp only [hk, Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero,
          show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
          ↓reduceIte]
        have hsub1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Nat.cast_sub (by omega)
        have hsub2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := Nat.cast_sub (by omega)
        push_cast; rw [hsub1, hsub2]; ring
      · simp only [hk, Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero,
          show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
          show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
        have hsub1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Nat.cast_sub (by omega)
        have hsub2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := Nat.cast_sub (by omega)
        have hsub3 : ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 := Nat.cast_sub (by omega)
        push_cast; rw [hsub1, hsub2, hsub3]; ring
    · have hk2 := hB.2.2.2 hu2
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with hk | hk | hk
      · simp only [numerSig, hu2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          hk, show 0 + 6 ≤ m by omega, ↓reduceIte, Nat.descFactorial_zero, one_mul, Nat.sub_zero,
          show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide]
        push_cast
        rw [sum_Icc_choose m (by omega)]
        ring
      · simp only [numerSig, hu2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          hk, show 1 + 6 ≤ m by omega, ↓reduceIte, Nat.descFactorial_one,
          show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide]
        push_cast
        rw [sum_Icc_choose (m - 1) (by omega)]
        have hsub : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Nat.cast_sub (by omega)
        have hpow : (2 : ℤ) * (2 : ℤ) ^ (m - 1) = (2 : ℤ) ^ m := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [hsub, ← mul_assoc]
        have hmul : (4 : ℤ) * (sc : ℤ) * ((m : ℤ) *
            ((2 : ℤ) ^ (m - 1) - 2 - 2 * ((m : ℤ) - 1) - ((m : ℤ) - 1) * ((m : ℤ) - 1 - 1))) =
          2 * (sc : ℤ) * (m : ℤ) * (2 * (2 : ℤ) ^ (m - 1)) +
            (-8 * (sc : ℤ) * (m : ℤ) + 4 * (sc : ℤ) * (m : ℤ) ^ 2 -
              4 * (sc : ℤ) * (m : ℤ) ^ 3) := by ring
        rw [hmul, hpow]; ring
      · by_cases hge : 8 ≤ m
        · simp only [numerSig, hu2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            hk, show 2 + 6 ≤ m by omega, ↓reduceIte, Nat.descFactorial_succ,
            Nat.descFactorial_zero, mul_one, Nat.sub_zero]
          push_cast
          rw [sum_Icc_choose (m - 2) (by omega)]
          have hsub1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Nat.cast_sub (by omega)
          have hsub2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := Nat.cast_sub (by omega)
          have hpow : (4 : ℤ) * (2 : ℤ) ^ (m - 2) = (2 : ℤ) ^ m := by
            have : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
            rw [this, ← pow_add, show 2 + (m - 2) = m by omega]
          rw [hsub1, hsub2, ← mul_assoc]
          have hmul : (4 : ℤ) * (sc : ℤ) * ((((m : ℤ) - 1) * (m : ℤ)) *
              ((2 : ℤ) ^ (m - 2) - 2 - 2 * ((m : ℤ) - 2) - ((m : ℤ) - 2) * ((m : ℤ) - 2 - 1))) =
            (-(sc : ℤ) * (m : ℤ) + (sc : ℤ) * (m : ℤ) ^ 2) * (4 * (2 : ℤ) ^ (m - 2)) +
              (16 * (sc : ℤ) * (m : ℤ) - 28 * (sc : ℤ) * (m : ℤ) ^ 2 +
                16 * (sc : ℤ) * (m : ℤ) ^ 3 - 4 * (sc : ℤ) * (m : ℤ) ^ 4) := by ring
          rw [hmul, hpow]; ring
        · have hm7 : m = 7 := by omega
          subst hm7
          simp only [numerSig, hu2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            hk, show ¬ (2 + 6 ≤ 7) by decide, ↓reduceIte]
          norm_num
          ring
  · simp [hv, polyC0, polyC1, polyC2, polyC3, polyC4, polyD0, polyD1, polyD2]

set_option maxRecDepth 4000 in
private lemma sum_polyC0 :
    (sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
      polyC0 a b c d e) = -1024 := rfl

set_option maxRecDepth 4000 in
private lemma sum_polyC1 :
    (sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
      polyC1 a b c d e) = -2048 := rfl

private lemma sum_polyC2 :
    (sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
      polyC2 a b c d e) = -1280 := by
  unfold sumFin4
  have h0 : (sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
      polyC2 0 b c d e) = -512 := rfl
  have h1 : (sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
      polyC2 1 b c d e) = -2560 := rfl
  have h2 : (sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
      polyC2 2 b c d e) = 4608 := rfl
  have h3 : (sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
      polyC2 3 b c d e) = -2816 := rfl
  change (sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e => polyC2 0 b c d e) +
      (sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e => polyC2 1 b c d e) +
      (sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e => polyC2 2 b c d e) +
      (sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e => polyC2 3 b c d e) = -1280
  rw [h0, h1, h2, h3]
  norm_num

set_option maxRecDepth 4000 in
private lemma sum_polyC3 :
    (sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
      polyC3 a b c d e) = -768 := rfl

set_option maxRecDepth 4000 in
private lemma sum_polyC4 :
    (sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
      polyC4 a b c d e) = 0 := rfl

set_option maxRecDepth 4000 in
private lemma sum_polyD0 :
    (sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
      polyD0 a b c d e) = 768 := rfl

set_option maxRecDepth 4000 in
private lemma sum_polyD1 :
    (sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
      polyD1 a b c d e) = 960 := rfl

set_option maxRecDepth 4000 in
private lemma sum_polyD2 :
    (sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
      polyD2 a b c d e) = 320 := rfl

private lemma sumFin4_cast (f : Fin 4 → ℕ) :
    ((sumFin4 f : ℕ) : ℤ) = sumFin4 (fun x => (f x : ℤ)) := by
  simp [sumFin4]

private lemma sumFin4_mul_left (c : ℤ) (f : Fin 4 → ℤ) :
    c * sumFin4 f = sumFin4 (fun x => c * f x) := by
  simp [sumFin4]; ring

private lemma sumFin4_mul_right (f : Fin 4 → ℤ) (c : ℤ) :
    sumFin4 f * c = sumFin4 (fun x => f x * c) := by
  simp [sumFin4]; ring

private lemma sumFin4_add (f g : Fin 4 → ℤ) :
    sumFin4 (fun x => f x + g x) = sumFin4 f + sumFin4 g := by
  simp [sumFin4]; ring

private lemma sumFin4_congr {α : Type*} [Add α] {f g : Fin 4 → α} (h : ∀ x, f x = g x) :
    sumFin4 f = sumFin4 g := by
  simp [sumFin4, h]

private lemma invalidCard_closed (m : ℕ) (hm : 7 ≤ m) :
    (128 : ℤ) * (invalidCard m : ℤ) =
      -1024 - 2048 * (m : ℤ) - 1280 * (m : ℤ) ^ 2 - 768 * (m : ℤ) ^ 3 +
        (768 + 960 * (m : ℤ) + 320 * (m : ℤ) ^ 2) * (2 : ℤ) ^ m := by
  have h32 := congrArg (fun x : ℕ => (4 : ℤ) * (x : ℤ)) (thirtytwo_mul_invalidCard m)
  simp only [Nat.cast_mul, Nat.cast_ofNat, sumFin4_cast, sumFin4_mul_left] at h32
  have hrhs :
      (sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
        (4 : ℤ) * ((if valid5b a b c d e = false then
          scale5b a b c d e * numerSig (uCard5b a b c d e) (fixedSum5b a b c d e) m
        else 0 : ℕ) : ℤ)) =
      -1024 + -2048 * (m : ℤ) + -1280 * (m : ℤ) ^ 2 + -768 * (m : ℤ) ^ 3 + 0 * (m : ℤ) ^ 4 +
        (768 + 960 * (m : ℤ) + 320 * (m : ℤ) ^ 2) * (2 : ℤ) ^ m := by
    calc
      _ = sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
            (polyC0 a b c d e +
            polyC1 a b c d e * (m : ℤ) +
            polyC2 a b c d e * (m : ℤ) ^ 2 +
            polyC3 a b c d e * (m : ℤ) ^ 3 +
            polyC4 a b c d e * (m : ℤ) ^ 4 +
            (polyD0 a b c d e + polyD1 a b c d e * (m : ℤ) +
              polyD2 a b c d e * (m : ℤ) ^ 2) * (2 : ℤ) ^ m) := by
          refine sumFin4_congr fun a => sumFin4_congr fun b => sumFin4_congr fun c =>
            sumFin4_congr fun d => sumFin4_congr fun e => term_eq_poly a b c d e m hm
      _ = (sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
            polyC0 a b c d e) +
          (sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
            polyC1 a b c d e) * (m : ℤ) +
          (sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
            polyC2 a b c d e) * (m : ℤ) ^ 2 +
          (sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
            polyC3 a b c d e) * (m : ℤ) ^ 3 +
          (sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
            polyC4 a b c d e) * (m : ℤ) ^ 4 +
          ((sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
              polyD0 a b c d e) +
           (sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
              polyD1 a b c d e) * (m : ℤ) +
           (sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
              polyD2 a b c d e) * (m : ℤ) ^ 2) * (2 : ℤ) ^ m := by
          simp only [sumFin4_add, ← sumFin4_mul_right]
      _ = _ := by
          rw [sum_polyC0, sum_polyC1, sum_polyC2, sum_polyC3, sum_polyC4,
            sum_polyD0, sum_polyD1, sum_polyD2]
  rw [hrhs] at h32
  linarith

private def numerSigSmall (u k m : ℕ) : ℕ :=
  if u = 0 then
    if m = k then m.factorial else 0
  else if u = 1 then
    if k + 3 ≤ m then m.descFactorial k else 0
  else if u = 2 then
    if k + 6 ≤ m then m.descFactorial k * (if m - k = 6 then 20 else 0) else 0
  else 0

private lemma numerSig_eq_small (u k m : ℕ) (hm : m ≤ 6) :
    numerSig u k m = numerSigSmall u k m := by
  unfold numerSig numerSigSmall
  split_ifs with h0 h1 h2 h3 h4 h5
  all_goals try rfl
  · have hmk : m - k = 6 := by omega
    rw [hmk]
    have h20 : (∑ j ∈ Finset.Icc 3 (6 - 3), Nat.choose 6 j) = 20 := by decide
    rw [h20]
  · omega

private lemma invalidCard_3 : invalidCard 3 = 124 := by
  have h := thirtytwo_mul_invalidCard 3
  simp_rw [numerSig_eq_small _ _ 3 (by decide)] at h
  have hr : (sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
      if valid5b a b c d e = false then
        scale5b a b c d e * numerSigSmall (uCard5b a b c d e) (fixedSum5b a b c d e) 3
      else 0) = 3968 := rfl
  omega

private lemma invalidCard_4 : invalidCard 4 = 600 := by
  have h := thirtytwo_mul_invalidCard 4
  simp_rw [numerSig_eq_small _ _ 4 (by decide)] at h
  have hr : (sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
      if valid5b a b c d e = false then
        scale5b a b c d e * numerSigSmall (uCard5b a b c d e) (fixedSum5b a b c d e) 4
      else 0) = 19200 := rfl
  omega

private lemma invalidCard_5 : invalidCard 5 = 2304 := by
  have h := thirtytwo_mul_invalidCard 5
  simp_rw [numerSig_eq_small _ _ 5 (by decide)] at h
  have hr : (sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
      if valid5b a b c d e = false then
        scale5b a b c d e * numerSigSmall (uCard5b a b c d e) (fixedSum5b a b c d e) 5
      else 0) = 73728 := rfl
  omega

private lemma invalidCard_6 : invalidCard 6 = 7264 := by
  have h := thirtytwo_mul_invalidCard 6
  simp_rw [numerSig_eq_small _ _ 6 (by decide)] at h
  have hr : (sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => sumFin4 fun e =>
      if valid5b a b c d e = false then
        scale5b a b c d e * numerSigSmall (uCard5b a b c d e) (fixedSum5b a b c d e) 6
      else 0) = 232448 := rfl
  omega

private lemma a_one : a 1 = 1 := by
  have h1 := a_add_invalidCard 1
  rw [show (1 + 2 : ℕ) = 3 by rfl, invalidCard_3] at h1
  exact Nat.add_right_cancel (h1.trans (by norm_num : 5 ^ 3 = 1 + 124))

private lemma a_two : a 2 = 25 := by
  have h1 := a_add_invalidCard 2
  rw [show (2 + 2 : ℕ) = 4 by rfl, invalidCard_4] at h1
  exact Nat.add_right_cancel (h1.trans (by norm_num : 5 ^ 4 = 25 + 600))

private lemma a_three : a 3 = 821 := by
  have h1 := a_add_invalidCard 3
  rw [show (3 + 2 : ℕ) = 5 by rfl, invalidCard_5] at h1
  exact Nat.add_right_cancel (h1.trans (by norm_num : 5 ^ 5 = 821 + 2304))

private lemma a_four : a 4 = 8361 := by
  have h1 := a_add_invalidCard 4
  rw [show (4 + 2 : ℕ) = 6 by rfl, invalidCard_6] at h1
  exact Nat.add_right_cancel (h1.trans (by norm_num : 5 ^ 6 = 8361 + 7264))

private lemma a_closed (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℤ) =
      5 ^ (n + 2) - (10 * (n : ℤ) ^ 2 + 70 * (n : ℤ) + 124) * 2 ^ n +
        2 * (3 * (n : ℤ) + 8) * ((n : ℤ) ^ 2 + 5 * (n : ℤ) + 8) := by
  by_cases hn2 : n = 2
  · subst hn2; norm_num [a_two]
  · by_cases hn3 : n = 3
    · subst hn3; norm_num [a_three]
    · by_cases hn4 : n = 4
      · subst hn4; norm_num [a_four]
      · have hge : 7 ≤ n + 2 := by omega
        have hadd : (a n : ℤ) + (invalidCard (n + 2) : ℤ) = (5 : ℤ) ^ (n + 2) := by
          exact_mod_cast a_add_invalidCard n
        have hinv := invalidCard_closed (n + 2) hge
        have hpow : (2 : ℤ) ^ (n + 2) = 4 * (2 : ℤ) ^ n := by rw [pow_add]; ring
        rw [hpow] at hinv
        push_cast at hinv
        linarith

private lemma a_five : a 5 = 57625 := by
  have h := a_closed 5 (by omega); norm_num at h; exact_mod_cast h

private lemma a_six : a 6 = 336617 := by
  have h := a_closed 6 (by omega); norm_num at h; exact_mod_cast h

private lemma a_seven : a 7 = 1817149 := by
  have h := a_closed 7 (by omega); norm_num at h; exact_mod_cast h

private lemma a_eight : a 8 = 9433849 := by
  have h := a_closed 8 (by omega); norm_num at h; exact_mod_cast h

private lemma a_nine : a 9 = 48036737 := by
  have h := a_closed 9 (by omega); norm_num at h; exact_mod_cast h

private lemma a_rec (n : ℕ) (hn : 9 < n) :
    (a n : ℤ) = 15 * a (n - 1) - 92 * a (n - 2) + 306 * a (n - 3) - 609 * a (n - 4) +
      747 * a (n - 5) - 554 * a (n - 6) + 228 * a (n - 7) - 40 * a (n - 8) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
  have h0 := a_closed (k + 10) (by omega)
  have h1 := a_closed (k + 9) (by omega)
  have h2 := a_closed (k + 8) (by omega)
  have h3 := a_closed (k + 7) (by omega)
  have h4 := a_closed (k + 6) (by omega)
  have h5 := a_closed (k + 5) (by omega)
  have h6 := a_closed (k + 4) (by omega)
  have h7 := a_closed (k + 3) (by omega)
  have h8 := a_closed (k + 2) (by omega)
  simp only [show k + 10 - 1 = k + 9 by omega, show k + 10 - 2 = k + 8 by omega,
    show k + 10 - 3 = k + 7 by omega, show k + 10 - 4 = k + 6 by omega,
    show k + 10 - 5 = k + 5 by omega, show k + 10 - 6 = k + 4 by omega,
    show k + 10 - 7 = k + 3 by omega, show k + 10 - 8 = k + 2 by omega]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  push_cast
  have hp5 : ∀ j, (5 : ℤ) ^ (k + (j + 4)) = (5 : ℤ) ^ j * (5 : ℤ) ^ (k + 4) := fun j => by
    rw [show k + (j + 4) = j + (k + 4) by omega, pow_add]
  have hp2 : ∀ j, (2 : ℤ) ^ (k + (j + 2)) = (2 : ℤ) ^ j * (2 : ℤ) ^ (k + 2) := fun j => by
    rw [show k + (j + 2) = j + (k + 2) by omega, pow_add]
  have e1 : k + 10 + 2 = k + (8 + 4) := by omega
  have e2 : k + 9 + 2 = k + (7 + 4) := by omega
  have e3 : k + 8 + 2 = k + (6 + 4) := by omega
  have e4 : k + 7 + 2 = k + (5 + 4) := by omega
  have e5 : k + 6 + 2 = k + (4 + 4) := by omega
  have e6 : k + 5 + 2 = k + (3 + 4) := by omega
  have e7 : k + 4 + 2 = k + (2 + 4) := by omega
  have e8 : k + 3 + 2 = k + (1 + 4) := by omega
  have e9 : k + 2 + 2 = k + 4 := by omega
  have f1 : k + 10 = k + (8 + 2) := by omega
  have f2 : k + 9 = k + (7 + 2) := by omega
  have f3 : k + 8 = k + (6 + 2) := by omega
  have f4 : k + 7 = k + (5 + 2) := by omega
  have f5 : k + 6 = k + (4 + 2) := by omega
  have f6 : k + 5 = k + (3 + 2) := by omega
  have f7 : k + 4 = k + (2 + 2) := by omega
  have f8 : k + 3 = k + (1 + 2) := by omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  rw [hp5 8, hp5 7, hp5 6, hp5 5, hp5 4, hp5 3, hp5 2, hp5 1]
  rw [show (2 : ℤ) ^ (k + 10) = (2 : ℤ) ^ (k + (8 + 2)) by rw [f1],
      show (2 : ℤ) ^ (k + 9) = (2 : ℤ) ^ (k + (7 + 2)) by rw [f2],
      show (2 : ℤ) ^ (k + 8) = (2 : ℤ) ^ (k + (6 + 2)) by rw [f3],
      show (2 : ℤ) ^ (k + 7) = (2 : ℤ) ^ (k + (5 + 2)) by rw [f4],
      show (2 : ℤ) ^ (k + 6) = (2 : ℤ) ^ (k + (4 + 2)) by rw [f5],
      show (2 : ℤ) ^ (k + 5) = (2 : ℤ) ^ (k + (3 + 2)) by rw [f6],
      show (2 : ℤ) ^ (k + 4) = (2 : ℤ) ^ (k + (2 + 2)) by rw [f7],
      show (2 : ℤ) ^ (k + 3) = (2 : ℤ) ^ (k + (1 + 2)) by rw [f8]]
  rw [hp2 8, hp2 7, hp2 6, hp2 5, hp2 4, hp2 3, hp2 2, hp2 1]
  ring

private lemma coeff_gf_mul_X_pow (k n : ℕ) :
    PowerSeries.coeff n (gf * PowerSeries.X ^ k) =
      if k ≤ n then PowerSeries.coeff (n - k) gf else 0 := by
  rw [mul_comm, PowerSeries.coeff_X_pow_mul']

private lemma coeff_C_mul_gf_mul_X_pow (c : ℤ) (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C c * (gf * PowerSeries.X ^ k)) =
      c * (if k ≤ n then PowerSeries.coeff (n - k) gf else 0) := by
  rw [PowerSeries.coeff_C_mul, coeff_gf_mul_X_pow]

private lemma coeff_C_mul_X_pow' (c : ℤ) (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X ^ k) =
      if n = k then c else 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> ring

private lemma gf_eq :
    gf * ((1 - PowerSeries.X) ^ 4 * (1 - 2 * PowerSeries.X) ^ 3 * (1 - 5 * PowerSeries.X)) =
      PowerSeries.X * (1 + 10 * PowerSeries.X + 538 * PowerSeries.X ^ 2 -
        1960 * PowerSeries.X ^ 3 + 701 * PowerSeries.X ^ 4 + 4706 * PowerSeries.X ^ 5 -
        7204 * PowerSeries.X ^ 6 + 4312 * PowerSeries.X ^ 7 - 960 * PowerSeries.X ^ 8) := by
  have hden : ((1 - PowerSeries.X : PowerSeries ℤ) ^ 4 * (1 - 2 * PowerSeries.X) ^ 3 *
      (1 - 5 * PowerSeries.X)) =
      1 - 15 * PowerSeries.X + 92 * PowerSeries.X ^ 2 - 306 * PowerSeries.X ^ 3 +
        609 * PowerSeries.X ^ 4 - 747 * PowerSeries.X ^ 5 + 554 * PowerSeries.X ^ 6 -
        228 * PowerSeries.X ^ 7 + 40 * PowerSeries.X ^ 8 := by ring
  have hnum : (PowerSeries.X : PowerSeries ℤ) * (1 + 10 * PowerSeries.X + 538 * PowerSeries.X ^ 2 -
        1960 * PowerSeries.X ^ 3 + 701 * PowerSeries.X ^ 4 + 4706 * PowerSeries.X ^ 5 -
        7204 * PowerSeries.X ^ 6 + 4312 * PowerSeries.X ^ 7 - 960 * PowerSeries.X ^ 8) =
      PowerSeries.C 1 * PowerSeries.X ^ 1 + PowerSeries.C 10 * PowerSeries.X ^ 2 +
        PowerSeries.C 538 * PowerSeries.X ^ 3 - PowerSeries.C 1960 * PowerSeries.X ^ 4 +
        PowerSeries.C 701 * PowerSeries.X ^ 5 + PowerSeries.C 4706 * PowerSeries.X ^ 6 -
        PowerSeries.C 7204 * PowerSeries.X ^ 7 + PowerSeries.C 4312 * PowerSeries.X ^ 8 -
        PowerSeries.C 960 * PowerSeries.X ^ 9 := by
    simp only [map_one, map_ofNat, pow_one]; ring
  rw [hden, hnum]
  ext n
  have hlhs : PowerSeries.coeff n (gf * (1 - 15 * PowerSeries.X + 92 * PowerSeries.X ^ 2 -
      306 * PowerSeries.X ^ 3 + 609 * PowerSeries.X ^ 4 - 747 * PowerSeries.X ^ 5 +
      554 * PowerSeries.X ^ 6 - 228 * PowerSeries.X ^ 7 + 40 * PowerSeries.X ^ 8)) =
      PowerSeries.coeff n gf -
      15 * (if 1 ≤ n then PowerSeries.coeff (n - 1) gf else 0) +
      92 * (if 2 ≤ n then PowerSeries.coeff (n - 2) gf else 0) -
      306 * (if 3 ≤ n then PowerSeries.coeff (n - 3) gf else 0) +
      609 * (if 4 ≤ n then PowerSeries.coeff (n - 4) gf else 0) -
      747 * (if 5 ≤ n then PowerSeries.coeff (n - 5) gf else 0) +
      554 * (if 6 ≤ n then PowerSeries.coeff (n - 6) gf else 0) -
      228 * (if 7 ≤ n then PowerSeries.coeff (n - 7) gf else 0) +
      40 * (if 8 ≤ n then PowerSeries.coeff (n - 8) gf else 0) := by
    have hexp : gf * (1 - 15 * PowerSeries.X + 92 * PowerSeries.X ^ 2 -
        306 * PowerSeries.X ^ 3 + 609 * PowerSeries.X ^ 4 - 747 * PowerSeries.X ^ 5 +
        554 * PowerSeries.X ^ 6 - 228 * PowerSeries.X ^ 7 + 40 * PowerSeries.X ^ 8) =
        gf - PowerSeries.C 15 * (gf * PowerSeries.X ^ 1) +
        PowerSeries.C 92 * (gf * PowerSeries.X ^ 2) -
        PowerSeries.C 306 * (gf * PowerSeries.X ^ 3) +
        PowerSeries.C 609 * (gf * PowerSeries.X ^ 4) -
        PowerSeries.C 747 * (gf * PowerSeries.X ^ 5) +
        PowerSeries.C 554 * (gf * PowerSeries.X ^ 6) -
        PowerSeries.C 228 * (gf * PowerSeries.X ^ 7) +
        PowerSeries.C 40 * (gf * PowerSeries.X ^ 8) := by
      simp only [map_ofNat, pow_one]; ring
    rw [hexp]
    simp only [map_sub, map_add, coeff_C_mul_gf_mul_X_pow]
  rw [hlhs]
  simp only [map_sub, map_add, coeff_C_mul_X_pow']
  have hgf0 : PowerSeries.coeff 0 gf = 0 := by simp [gf]
  have hgfpos : ∀ k, 0 < k → PowerSeries.coeff k gf = (a k : ℤ) := fun k hk => by
    simp [gf, Nat.ne_of_gt hk]
  match n with
  | 0 => simp [hgf0]
  | 1 => simp [hgf0, hgfpos, a_one]
  | 2 => simp [hgf0, hgfpos, a_one, a_two]
  | 3 => simp [hgf0, hgfpos, a_one, a_two, a_three]
  | 4 => simp [hgf0, hgfpos, a_one, a_two, a_three, a_four]
  | 5 => simp [hgf0, hgfpos, a_one, a_two, a_three, a_four, a_five]
  | 6 => simp [hgf0, hgfpos, a_one, a_two, a_three, a_four, a_five, a_six]
  | 7 => simp [hgf0, hgfpos, a_one, a_two, a_three, a_four, a_five, a_six, a_seven]
  | 8 => simp [hgf0, hgfpos, a_one, a_two, a_three, a_four, a_five, a_six, a_seven, a_eight]
  | 9 => simp [hgfpos, a_one, a_two, a_three, a_four, a_five, a_six, a_seven, a_eight, a_nine]
  | k + 10 =>
    have hrec := a_rec (k + 10) (by omega)
    simp only [show 1 ≤ k + 10 by omega, show 2 ≤ k + 10 by omega, show 3 ≤ k + 10 by omega,
      show 4 ≤ k + 10 by omega, show 5 ≤ k + 10 by omega, show 6 ≤ k + 10 by omega,
      show 7 ≤ k + 10 by omega, show 8 ≤ k + 10 by omega, show k + 10 ≠ 1 by omega,
      show k + 10 ≠ 2 by omega, show k + 10 ≠ 3 by omega, show k + 10 ≠ 4 by omega,
      show k + 10 ≠ 5 by omega, show k + 10 ≠ 6 by omega, show k + 10 ≠ 7 by omega,
      show k + 10 ≠ 8 by omega, show k + 10 ≠ 9 by omega, ↓reduceIte]
    rw [hgfpos (k + 10) (by omega), hgfpos (k + 10 - 1) (by omega),
      hgfpos (k + 10 - 2) (by omega), hgfpos (k + 10 - 3) (by omega),
      hgfpos (k + 10 - 4) (by omega), hgfpos (k + 10 - 5) (by omega),
      hgfpos (k + 10 - 6) (by omega), hgfpos (k + 10 - 7) (by omega),
      hgfpos (k + 10 - 8) (by omega)]
    linarith

end OMA.Proof_oeis_a183879

theorem OMA.solution : type_of% @OMA.S_oeis_a183879.main :=
  ⟨OMA.Proof_oeis_a183879.a_one,
   OMA.Proof_oeis_a183879.a_closed,
   OMA.Proof_oeis_a183879.a_rec,
   OMA.Proof_oeis_a183879.gf_eq⟩
