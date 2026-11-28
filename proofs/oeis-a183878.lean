import OMAStatements.S_oeis_a183878

namespace OMA.Proof_oeis_a183878

open OMA.S_oeis_a183878

private def count {m : ℕ} (w : Fin m → Fin 4) (r : Fin 4) : ℕ :=
  (Finset.univ.filter (fun i => w i = r)).card

private lemma count_eq_sum {m : ℕ} (w : Fin m → Fin 4) (r : Fin 4) :
    count w r = ∑ i : Fin m, if w i = r then 1 else 0 := by
  unfold count
  rw [Finset.card_filter]

private lemma sum_count {m : ℕ} (w : Fin m → Fin 4) :
    ∑ r : Fin 4, count w r = m := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin 4))) (f := w) (fun _ _ => Finset.mem_univ _)
  simpa [count] using h.symm

private lemma count_snoc {m : ℕ} (w : Fin m → Fin 4) (r x : Fin 4) :
    count (Fin.snoc w r) x = count w x + if r = x then 1 else 0 := by
  rw [count_eq_sum, count_eq_sum, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private def exactWords (m : ℕ) (c : Fin 4 → ℕ) : Finset (Fin m → Fin 4) :=
  Finset.univ.filter (fun w => ∀ r, count w r = c r)

private lemma card_exactWords : ∀ (m : ℕ) (c : Fin 4 → ℕ),
    (∑ r : Fin 4, c r = m) →
    (exactWords m c).card * ∏ r : Fin 4, (c r).factorial = m.factorial
  | 0, c, hc => by
    have hc0 : ∀ r : Fin 4, c r = 0 := by
      intro r
      have hle : c r ≤ ∑ x : Fin 4, c x :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      omega
    have heq : exactWords 0 c = Finset.univ := by
      ext w
      simp [exactWords, count, hc0]
    simp [heq, hc0]
  | m + 1, c, hc => by
    have hpart : (exactWords (m + 1) c).card =
        ∑ r : Fin 4, ((exactWords (m + 1) c).filter (fun w => w (Fin.last m) = r)).card := by
      exact Finset.card_eq_sum_card_fiberwise (f := fun w : Fin (m + 1) → Fin 4 => w (Fin.last m))
        (fun _ _ => Finset.mem_univ _)
    rw [hpart, Finset.sum_mul]
    have hterm : ∀ r : Fin 4,
        ((exactWords (m + 1) c).filter (fun w => w (Fin.last m) = r)).card *
          ∏ x : Fin 4, (c x).factorial = c r * m.factorial := by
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
      · set c' : Fin 4 → ℕ := Function.update c r (c r - 1)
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
        have hsum' : ∑ x : Fin 4, c' x = m := by
          have h1 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ r)
          have h2 := Finset.add_sum_erase Finset.univ c' (Finset.mem_univ r)
          have h3 : ∑ x ∈ Finset.univ.erase r, c' x = ∑ x ∈ Finset.univ.erase r, c x := by
            refine Finset.sum_congr rfl fun x hx => ?_
            exact Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
          have hcr' : c' r = c r - 1 := Function.update_self r (c r - 1) c
          rw [hcr', h3] at h2
          omega
        have hprod : ∏ x : Fin 4, (c x).factorial = c r * ∏ x : Fin 4, (c' x).factorial := by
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
      ∑ r : Fin 4, ((exactWords (m + 1) c).filter (fun w => w (Fin.last m) = r)).card *
          ∏ x : Fin 4, (c x).factorial
        = ∑ r : Fin 4, c r * m.factorial := Finset.sum_congr rfl (fun r _ => hterm r)
      _ = (∑ r : Fin 4, c r) * m.factorial := (Finset.sum_mul _ _ _).symm
      _ = (m + 1) * m.factorial := by rw [hc]
      _ = (m + 1).factorial := rfl

private def sig {m : ℕ} (w : Fin m → Fin 4) : Fin 4 → Fin 4 :=
  fun r => ⟨min (count w r) 3, by omega⟩

private def ValidSig (s : Fin 4 → Fin 4) : Prop :=
  ∀ r : Fin 4, s r ≠ 0 →
    ∃ a b : Fin 4, a + b = r ∧
      if a = b then
        if a = r then 3 ≤ (s a : ℕ) else 2 ≤ (s a : ℕ)
      else
        (if a = r then 2 else 1) ≤ (s a : ℕ) ∧ (if b = r then 2 else 1) ≤ (s b : ℕ)

private instance (s : Fin 4 → Fin 4) : Decidable (ValidSig s) := by
  unfold ValidSig
  infer_instance

private lemma valid_iff_validSig {m : ℕ} (w : Fin m → Fin 4) :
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

private def U (s : Fin 4 → Fin 4) : Finset (Fin 4) :=
  Finset.univ.filter (fun r => s r = 3)

private def F (s : Fin 4 → Fin 4) : Finset (Fin 4) :=
  Finset.univ.filter (fun r => s r ≠ 3)

private def fixedSum (s : Fin 4 → Fin 4) : ℕ :=
  ∑ r ∈ F s, (s r : ℕ)

private def fixedFact (s : Fin 4 → Fin 4) : ℕ :=
  ∏ r ∈ F s, (s r : ℕ).factorial

private def scale (s : Fin 4 → Fin 4) : ℕ :=
  16 / fixedFact s

private lemma fixedFact_dvd_16 (s : Fin 4 → Fin 4) : fixedFact s ∣ 16 := by
  have h1 : fixedFact s ∣ ∏ _r ∈ F s, (2 : ℕ) := by
    refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr => ?_
    rw [F, Finset.mem_filter] at hr
    have hlt : (s r : ℕ) < 3 := by
      have hle : (s r : ℕ) < 4 := (s r).isLt
      have hne : (s r : ℕ) ≠ 3 := fun h => hr.2 (Fin.ext h)
      omega
    interval_cases (s r : ℕ) <;> norm_num
  rw [Finset.prod_const] at h1
  have hcard : (F s).card ≤ 4 := by
    calc (F s).card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ _
      _ = 4 := Fintype.card_fin 4
  exact dvd_trans h1 (by
    have : 2 ^ (F s).card ∣ 2 ^ 4 := Nat.pow_dvd_pow 2 hcard
    simpa using this)

private lemma scale_mul_fixedFact (s : Fin 4 → Fin 4) :
    scale s * fixedFact s = 16 :=
  Nat.div_mul_cancel (fixedFact_dvd_16 s)

private def numerSig (s : Fin 4 → Fin 4) (m : ℕ) : ℕ :=
  if (U s).card = 0 then
    if m = fixedSum s then m.factorial else 0
  else if (U s).card = 1 then
    if fixedSum s + 3 ≤ m then m.descFactorial (fixedSum s) else 0
  else if (U s).card = 2 then
    if fixedSum s + 6 ≤ m then
      m.descFactorial (fixedSum s) *
        ∑ k ∈ Finset.Icc 3 (m - fixedSum s - 3), (m - fixedSum s).choose k
    else 0
  else 0

private lemma sig_eq_iff {m : ℕ} (w : Fin m → Fin 4) (s : Fin 4 → Fin 4) :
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

private lemma fiberCard_mul_fixedFact (m : ℕ) (s : Fin 4 → Fin 4) (hU : (U s).card ≤ 2) :
    (Finset.univ.filter (fun w : Fin m → Fin 4 => sig w = s)).card * fixedFact s =
      numerSig s m := by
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
      have heq : Finset.univ.filter (fun w : Fin m → Fin 4 => sig w = s) =
          exactWords m (fun r => (s r : ℕ)) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, exactWords, sig_eq_iff,
          hFuniv, hUempty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true,
          true_implies]
      rw [heq, fixedFact, hFuniv, ← hm]
      exact card_exactWords m (fun r => (s r : ℕ)) (by rw [hm, fixedSum, hFuniv])
    · simp only [hm, ↓reduceIte]
      have hempty : Finset.univ.filter (fun w : Fin m → Fin 4 => sig w = s) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [Finset.mem_filter] at hw
        have hF := ((sig_eq_iff w s).mp hw.2).1
        have hsum : ∑ r : Fin 4, count w r = fixedSum s := by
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
      set c : Fin 4 → ℕ := fun r => if r = u then m - fixedSum s else (s r : ℕ)
      have heq : Finset.univ.filter (fun w : Fin m → Fin 4 => sig w = s) = exactWords m c := by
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
      have hsumc : ∑ r : Fin 4, c r = m := by
        rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ u)]
        have hsumF : ∑ r ∈ Finset.univ.erase u, c r = fixedSum s := by
          rw [fixedSum, hFer]
          refine Finset.sum_congr rfl fun r hr => ?_
          simp [c, Finset.ne_of_mem_erase hr]
        simp only [c, ↓reduceIte, hsumF]
        omega
      have hprodc : ∏ r : Fin 4, (c r).factorial = (m - fixedSum s).factorial * fixedFact s := by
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
        (Finset.univ.filter (fun w : Fin m → Fin 4 => sig w = s)).card * fixedFact s *
            (m - fixedSum s).factorial
          = (Finset.univ.filter (fun w : Fin m → Fin 4 => sig w = s)).card *
              ((m - fixedSum s).factorial * fixedFact s) := by ring
        _ = m.factorial := hcard
        _ = m.descFactorial (fixedSum s) * (m - fixedSum s).factorial :=
            (descFactorial_mul_factorial m (fixedSum s) (by omega)).symm
    · simp only [hm, ↓reduceIte]
      have hempty : Finset.univ.filter (fun w : Fin m → Fin 4 => sig w = s) = ∅ := by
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
      have hpart : (Finset.univ.filter (fun w : Fin m → Fin 4 => sig w = s)).card =
          ∑ k ∈ Finset.Icc 3 (rem - 3),
            ((Finset.univ.filter (fun w : Fin m → Fin 4 => sig w = s)).filter
              (fun w => count w u = k)).card := by
        refine Finset.card_eq_sum_card_fiberwise (f := fun w : Fin m → Fin 4 => count w u) ?_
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
      set c : Fin 4 → ℕ := fun r =>
        if r = u then k else if r = v then rem - k else (s r : ℕ)
      have heq : (Finset.univ.filter (fun w : Fin m → Fin 4 => sig w = s)).filter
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
      have hsumc : ∑ r : Fin 4, c r = m := by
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
      have hprodc : ∏ r : Fin 4, (c r).factorial =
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
        ((Finset.univ.filter (fun w : Fin m → Fin 4 => sig w = s)).filter
            (fun w => count w u = k)).card * fixedFact s * (k.factorial * (rem - k).factorial)
          = ((Finset.univ.filter (fun w : Fin m → Fin 4 => sig w = s)).filter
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
      have hempty : Finset.univ.filter (fun w : Fin m → Fin 4 => sig w = s) = ∅ := by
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

private def toFun4 (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 4 → Fin 4 :=
  ![t.1, t.2.1, t.2.2.1, t.2.2.2]

private def equiv4 : (Fin 4 → Fin 4) ≃ Fin 4 × Fin 4 × Fin 4 × Fin 4 where
  toFun s := (s 0, s 1, s 2, s 3)
  invFun := toFun4
  left_inv s := by
    funext i
    fin_cases i <;> rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

private lemma invalid_U_le_two :
    ∀ a b c d : Fin 4, ¬ ValidSig (toFun4 (a, b, c, d)) →
      (U (toFun4 (a, b, c, d))).card ≤ 2 := by
  decide

private lemma invalid_bounds :
    ∀ a b c d : Fin 4, ¬ ValidSig (toFun4 (a, b, c, d)) →
      ((U (toFun4 (a, b, c, d))).card = 0 → fixedSum (toFun4 (a, b, c, d)) ≤ 5) ∧
      ((U (toFun4 (a, b, c, d))).card = 1 → fixedSum (toFun4 (a, b, c, d)) ≤ 3) ∧
      ((U (toFun4 (a, b, c, d))).card = 2 → fixedSum (toFun4 (a, b, c, d)) ≤ 1) := by
  decide

private def invalidCard (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin m → Fin 4 => ¬ Valid w)).card

private lemma a_add_invalidCard (n : ℕ) :
    a n + invalidCard (n + 2) = 4 ^ (n + 2) := by
  unfold a invalidCard
  rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

private lemma sixteen_mul_invalidCard (m : ℕ) :
    16 * invalidCard m =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        if ¬ ValidSig (toFun4 (a, b, c, d)) then
          scale (toFun4 (a, b, c, d)) * numerSig (toFun4 (a, b, c, d)) m
        else 0 := by
  have h1 : invalidCard m =
      ∑ s ∈ Finset.univ.filter (fun s : Fin 4 → Fin 4 => ¬ ValidSig s),
        (Finset.univ.filter (fun w : Fin m → Fin 4 => sig w = s)).card := by
    unfold invalidCard
    have hfilt : Finset.univ.filter (fun w : Fin m → Fin 4 => ¬ Valid w) =
        Finset.univ.filter (fun w : Fin m → Fin 4 => ¬ ValidSig (sig w)) := by
      ext w; simp [valid_iff_validSig]
    rw [hfilt]
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun w : Fin m → Fin 4 => ¬ ValidSig (sig w)))
      (t := Finset.univ.filter (fun s : Fin 4 → Fin 4 => ¬ ValidSig s))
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
  have h2 : ∑ s : Fin 4 → Fin 4,
      (if ¬ ValidSig s then
        16 * (Finset.univ.filter (fun w : Fin m → Fin 4 => sig w = s)).card
      else 0) =
      ∑ s : Fin 4 → Fin 4,
      (if ¬ ValidSig s then scale s * numerSig s m else 0) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : ValidSig s
    · simp [hs]
    · simp only [hs, not_false_eq_true, ↓reduceIte]
      have hU : (U s).card ≤ 2 := by
        have h := invalid_U_le_two (s 0) (s 1) (s 2) (s 3)
        have heq : toFun4 (s 0, s 1, s 2, s 3) = s := equiv4.left_inv s
        rw [heq] at h
        exact h hs
      calc
        16 * (Finset.univ.filter (fun w : Fin m → Fin 4 => sig w = s)).card
          = scale s * ((Finset.univ.filter (fun w : Fin m → Fin 4 => sig w = s)).card *
              fixedFact s) := by
            rw [← scale_mul_fixedFact s]; ring
        _ = scale s * numerSig s m := by rw [fiberCard_mul_fixedFact m s hU]
  rw [h2]
  rw [← Equiv.sum_comp equiv4.symm]
  simp_rw [Fintype.sum_prod_type]
  rfl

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

private def polyC0 (s : Fin 4 → Fin 4) : ℤ :=
  if ¬ ValidSig s then
    let u := (U s).card
    let k := fixedSum s
    let sc : ℤ := (scale s : ℤ)
    if u = 1 then
      if k = 0 then 4 * sc else 0
    else if u = 2 then
      if k = 0 then -8 * sc else 0
    else 0
  else 0

private def polyC1 (s : Fin 4 → Fin 4) : ℤ :=
  if ¬ ValidSig s then
    let u := (U s).card
    let k := fixedSum s
    let sc : ℤ := (scale s : ℤ)
    if u = 1 then
      if k = 1 then 4 * sc
      else if k = 2 then -4 * sc
      else if k = 3 then 8 * sc
      else 0
    else if u = 2 then
      if k = 0 then -4 * sc
      else if k = 1 then -8 * sc
      else 0
    else 0
  else 0

private def polyC2 (s : Fin 4 → Fin 4) : ℤ :=
  if ¬ ValidSig s then
    let u := (U s).card
    let k := fixedSum s
    let sc : ℤ := (scale s : ℤ)
    if u = 1 then
      if k = 2 then 4 * sc
      else if k = 3 then -12 * sc
      else 0
    else if u = 2 then
      if k = 0 then -4 * sc
      else if k = 1 then 4 * sc
      else 0
    else 0
  else 0

private def polyC3 (s : Fin 4 → Fin 4) : ℤ :=
  if ¬ ValidSig s then
    let u := (U s).card
    let k := fixedSum s
    let sc : ℤ := (scale s : ℤ)
    if u = 1 then
      if k = 3 then 4 * sc else 0
    else if u = 2 then
      if k = 1 then -4 * sc else 0
    else 0
  else 0

private def polyD0 (s : Fin 4 → Fin 4) : ℤ :=
  if ¬ ValidSig s then
    let u := (U s).card
    let k := fixedSum s
    let sc : ℤ := (scale s : ℤ)
    if u = 2 then
      if k = 0 then 4 * sc else 0
    else 0
  else 0

private def polyD1 (s : Fin 4 → Fin 4) : ℤ :=
  if ¬ ValidSig s then
    let u := (U s).card
    let k := fixedSum s
    let sc : ℤ := (scale s : ℤ)
    if u = 2 then
      if k = 1 then 2 * sc else 0
    else 0
  else 0

private lemma term_eq_poly (a b c d : Fin 4) (m : ℕ) (hm : 6 ≤ m) :
    (4 : ℤ) * ((if ¬ ValidSig (toFun4 (a, b, c, d)) then
        scale (toFun4 (a, b, c, d)) * numerSig (toFun4 (a, b, c, d)) m else 0 : ℕ) : ℤ) =
      polyC0 (toFun4 (a, b, c, d)) +
      polyC1 (toFun4 (a, b, c, d)) * (m : ℤ) +
      polyC2 (toFun4 (a, b, c, d)) * (m : ℤ) ^ 2 +
      polyC3 (toFun4 (a, b, c, d)) * (m : ℤ) ^ 3 +
      (polyD0 (toFun4 (a, b, c, d)) + polyD1 (toFun4 (a, b, c, d)) * (m : ℤ)) * (2 : ℤ) ^ m := by
  set s := toFun4 (a, b, c, d)
  by_cases hs : ValidSig s
  · simp [hs, polyC0, polyC1, polyC2, polyC3, polyD0, polyD1]
  · have hU : (U s).card ≤ 2 := invalid_U_le_two a b c d hs
    have hB : ((U s).card = 0 → fixedSum s ≤ 5) ∧
        ((U s).card = 1 → fixedSum s ≤ 3) ∧
        ((U s).card = 2 → fixedSum s ≤ 1) := invalid_bounds a b c d hs
    simp only [hs, not_false_eq_true, ↓reduceIte, polyC0, polyC1, polyC2, polyC3, polyD0, polyD1,
      Nat.cast_mul]
    have hU_cases : (U s).card = 0 ∨ (U s).card = 1 ∨ (U s).card = 2 := by omega
    rcases hU_cases with hu0 | hu1 | hu2
    · have hk5 := hB.1 hu0
      have hne : m ≠ fixedSum s := by omega
      simp [numerSig, hu0, hne]
    · have hk3 := hB.2.1 hu1
      have hge : fixedSum s + 3 ≤ m := by omega
      simp only [numerSig, hu1, show (1 : ℕ) ≠ 0 by decide, hge, ↓reduceIte]
      have hk_cases : fixedSum s = 0 ∨ fixedSum s = 1 ∨ fixedSum s = 2 ∨ fixedSum s = 3 := by omega
      rcases hk_cases with hk | hk | hk | hk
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
    · have hk1 := hB.2.2 hu2
      have hk_cases : fixedSum s = 0 ∨ fixedSum s = 1 := by omega
      rcases hk_cases with hk | hk
      · simp only [numerSig, hu2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          hk, show 0 + 6 ≤ m by omega, ↓reduceIte, Nat.descFactorial_zero, one_mul, Nat.sub_zero,
          show (0 : ℕ) ≠ 1 by decide]
        push_cast
        rw [sum_Icc_choose m (by omega)]
        ring
      · by_cases hge : 7 ≤ m
        · simp only [numerSig, hu2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            hk, show 1 + 6 ≤ m by omega, ↓reduceIte, Nat.descFactorial_one,
            show (1 : ℕ) ≠ 0 by decide]
          push_cast
          rw [sum_Icc_choose (m - 1) (by omega)]
          have hsub : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Nat.cast_sub (by omega)
          have hpow : (2 : ℤ) * (2 : ℤ) ^ (m - 1) = (2 : ℤ) ^ m := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          rw [hsub, ← mul_assoc]
          have hmul : (4 : ℤ) * (scale s : ℤ) * ((m : ℤ) *
              ((2 : ℤ) ^ (m - 1) - 2 - 2 * ((m : ℤ) - 1) - ((m : ℤ) - 1) * ((m : ℤ) - 1 - 1))) =
            2 * (scale s : ℤ) * (m : ℤ) * (2 * (2 : ℤ) ^ (m - 1)) +
              (-8 * (scale s : ℤ) * (m : ℤ) + 4 * (scale s : ℤ) * (m : ℤ) ^ 2 -
                4 * (scale s : ℤ) * (m : ℤ) ^ 3) := by ring
          rw [hmul, hpow]; ring
        · have hm6 : m = 6 := by omega
          subst hm6
          simp only [numerSig, hu2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            hk, show ¬ (1 + 6 ≤ 6) by decide, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
          norm_num
          ring

private lemma sum_polyC0 :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, polyC0 (toFun4 (a, b, c, d)) = -192 := by
  decide

private lemma sum_polyC1 :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, polyC1 (toFun4 (a, b, c, d)) = -128 := by
  decide

private lemma sum_polyC2 :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, polyC2 (toFun4 (a, b, c, d)) = -192 := by
  decide

private lemma sum_polyC3 :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, polyC3 (toFun4 (a, b, c, d)) = 128 := by
  decide

private lemma sum_polyD0 :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, polyD0 (toFun4 (a, b, c, d)) = 192 := by
  decide

private lemma sum_polyD1 :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, polyD1 (toFun4 (a, b, c, d)) = 128 := by
  decide

private lemma invalidCard_closed (m : ℕ) (hm : 6 ≤ m) :
    (invalidCard m : ℤ) =
      -3 - 2 * (m : ℤ) - 3 * (m : ℤ) ^ 2 + 2 * (m : ℤ) ^ 3 +
        (3 + 2 * (m : ℤ)) * (2 : ℤ) ^ m := by
  have h16 := congrArg (fun x : ℕ => (4 : ℤ) * (x : ℤ)) (sixteen_mul_invalidCard m)
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Finset.mul_sum] at h16
  have hrhs :
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        (4 : ℤ) * ((if ¬ ValidSig (toFun4 (a, b, c, d)) then
          scale (toFun4 (a, b, c, d)) * numerSig (toFun4 (a, b, c, d)) m else 0 : ℕ) : ℤ) =
      -192 + -128 * (m : ℤ) + -192 * (m : ℤ) ^ 2 + 128 * (m : ℤ) ^ 3 +
        (192 + 128 * (m : ℤ)) * (2 : ℤ) ^ m := by
    calc
      _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            (polyC0 (toFun4 (a, b, c, d)) +
            polyC1 (toFun4 (a, b, c, d)) * (m : ℤ) +
            polyC2 (toFun4 (a, b, c, d)) * (m : ℤ) ^ 2 +
            polyC3 (toFun4 (a, b, c, d)) * (m : ℤ) ^ 3 +
            (polyD0 (toFun4 (a, b, c, d)) + polyD1 (toFun4 (a, b, c, d)) * (m : ℤ)) *
              (2 : ℤ) ^ m) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => term_eq_poly a b c d m hm
      _ = (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, polyC0 (toFun4 (a, b, c, d))) +
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, polyC1 (toFun4 (a, b, c, d))) * (m : ℤ) +
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, polyC2 (toFun4 (a, b, c, d))) * (m : ℤ) ^ 2 +
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, polyC3 (toFun4 (a, b, c, d))) * (m : ℤ) ^ 3 +
          ((∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, polyD0 (toFun4 (a, b, c, d))) +
           (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, polyD1 (toFun4 (a, b, c, d))) * (m : ℤ)) *
            (2 : ℤ) ^ m := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = _ := by rw [sum_polyC0, sum_polyC1, sum_polyC2, sum_polyC3, sum_polyD0, sum_polyD1]
  rw [hrhs] at h16
  linarith

private lemma invalidCard_3 : invalidCard 3 = 60 := by
  have h := sixteen_mul_invalidCard 3
  have hr : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      if ¬ ValidSig (toFun4 (a, b, c, d)) then
        scale (toFun4 (a, b, c, d)) * numerSig (toFun4 (a, b, c, d)) 3 else 0) = 960 := by decide
  omega

private lemma invalidCard_4 : invalidCard 4 = 221 := by
  have h := sixteen_mul_invalidCard 4
  have hr : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      if ¬ ValidSig (toFun4 (a, b, c, d)) then
        scale (toFun4 (a, b, c, d)) * numerSig (toFun4 (a, b, c, d)) 4 else 0) = 3536 := by decide
  omega

private lemma invalidCard_5 : invalidCard 5 = 578 := by
  have h := sixteen_mul_invalidCard 5
  have hr : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      if ¬ ValidSig (toFun4 (a, b, c, d)) then
        scale (toFun4 (a, b, c, d)) * numerSig (toFun4 (a, b, c, d)) 5 else 0) = 9248 := by decide
  omega

private lemma a_one : a 1 = 4 := by
  have h1 := a_add_invalidCard 1
  rw [show (1 + 2 : ℕ) = 3 by rfl, invalidCard_3] at h1
  exact Nat.add_right_cancel (h1.trans (by norm_num : 4 ^ 3 = 4 + 60))

private lemma a_two : a 2 = 35 := by
  have h1 := a_add_invalidCard 2
  rw [show (2 + 2 : ℕ) = 4 by rfl, invalidCard_4] at h1
  exact Nat.add_right_cancel (h1.trans (by norm_num : 4 ^ 4 = 35 + 221))

private lemma a_three : a 3 = 446 := by
  have h1 := a_add_invalidCard 3
  rw [show (3 + 2 : ℕ) = 5 by rfl, invalidCard_5] at h1
  exact Nat.add_right_cancel (h1.trans (by norm_num : 4 ^ 5 = 446 + 578))

private lemma a_closed (n : ℕ) (hn : 3 ≤ n) :
    (a n : ℤ) =
      4 ^ (n + 2) - (2 * (n : ℤ) + 7) * 2 ^ (n + 2) - 2 * (n : ℤ) ^ 3 - 9 * (n : ℤ) ^ 2 -
        10 * (n : ℤ) + 3 := by
  by_cases hn3 : n = 3
  · subst hn3; norm_num [a_three]
  · have hge : 6 ≤ n + 2 := by omega
    have hadd : (a n : ℤ) + (invalidCard (n + 2) : ℤ) = (4 : ℤ) ^ (n + 2) := by
      exact_mod_cast a_add_invalidCard n
    have hinv := invalidCard_closed (n + 2) hge
    push_cast at hinv
    linarith

private lemma a_four : a 4 = 2827 := by
  have h := a_closed 4 (by omega)
  norm_num at h
  exact_mod_cast h

private lemma a_five : a 5 = 13686 := by
  have h := a_closed 5 (by omega)
  norm_num at h
  exact_mod_cast h

private lemma a_six : a 6 = 59859 := by
  have h := a_closed 6 (by omega)
  norm_num at h
  exact_mod_cast h

private lemma a_seven : a 7 = 250198 := by
  have h := a_closed 7 (by omega)
  norm_num at h
  exact_mod_cast h

private lemma a_eight : a 8 = 1023347 := by
  have h := a_closed 8 (by omega)
  norm_num at h
  exact_mod_cast h

private lemma a_nine : a 9 = 4140830 := by
  have h := a_closed 9 (by omega)
  norm_num at h
  exact_mod_cast h

private lemma a_rec (n : ℕ) (hn : 9 < n) :
    (a n : ℤ) = 12 * a (n - 1) - 58 * a (n - 2) + 148 * a (n - 3) - 217 * a (n - 4) +
      184 * a (n - 5) - 84 * a (n - 6) + 16 * a (n - 7) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
  have h0 := a_closed (k + 10) (by omega)
  have h1 := a_closed (k + 9) (by omega)
  have h2 := a_closed (k + 8) (by omega)
  have h3 := a_closed (k + 7) (by omega)
  have h4 := a_closed (k + 6) (by omega)
  have h5 := a_closed (k + 5) (by omega)
  have h6 := a_closed (k + 4) (by omega)
  have h7 := a_closed (k + 3) (by omega)
  simp only [show k + 10 - 1 = k + 9 by omega, show k + 10 - 2 = k + 8 by omega,
    show k + 10 - 3 = k + 7 by omega, show k + 10 - 4 = k + 6 by omega,
    show k + 10 - 5 = k + 5 by omega, show k + 10 - 6 = k + 4 by omega,
    show k + 10 - 7 = k + 3 by omega]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  have hp4 : ∀ j, (4 : ℤ) ^ (k + (j + 5)) = (4 : ℤ) ^ j * (4 : ℤ) ^ (k + 5) := fun j => by
    rw [show k + (j + 5) = j + (k + 5) by omega, pow_add]
  have hp2 : ∀ j, (2 : ℤ) ^ (k + (j + 5)) = (2 : ℤ) ^ j * (2 : ℤ) ^ (k + 5) := fun j => by
    rw [show k + (j + 5) = j + (k + 5) by omega, pow_add]
  have e1 : k + 10 + 2 = k + (7 + 5) := by omega
  have e2 : k + 9 + 2 = k + (6 + 5) := by omega
  have e3 : k + 8 + 2 = k + (5 + 5) := by omega
  have e4 : k + 7 + 2 = k + (4 + 5) := by omega
  have e5 : k + 6 + 2 = k + (3 + 5) := by omega
  have e6 : k + 5 + 2 = k + (2 + 5) := by omega
  have e7 : k + 4 + 2 = k + (1 + 5) := by omega
  have e8 : k + 3 + 2 = k + 5 := by omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  rw [hp4 7, hp4 6, hp4 5, hp4 4, hp4 3, hp4 2, hp4 1,
      hp2 7, hp2 6, hp2 5, hp2 4, hp2 3, hp2 2, hp2 1]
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
    gf * ((1 - PowerSeries.X) ^ 4 * (1 - 2 * PowerSeries.X) ^ 2 * (1 - 4 * PowerSeries.X)) =
      PowerSeries.X * (4 - 13 * PowerSeries.X + 258 * PowerSeries.X ^ 2 -
        1087 * PowerSeries.X ^ 3 + 1318 * PowerSeries.X ^ 4 + 444 * PowerSeries.X ^ 5 -
        2040 * PowerSeries.X ^ 6 + 1536 * PowerSeries.X ^ 7 - 384 * PowerSeries.X ^ 8) := by
  have hden : ((1 - PowerSeries.X : PowerSeries ℤ) ^ 4 * (1 - 2 * PowerSeries.X) ^ 2 *
      (1 - 4 * PowerSeries.X)) =
      1 - 12 * PowerSeries.X + 58 * PowerSeries.X ^ 2 - 148 * PowerSeries.X ^ 3 +
        217 * PowerSeries.X ^ 4 - 184 * PowerSeries.X ^ 5 + 84 * PowerSeries.X ^ 6 -
        16 * PowerSeries.X ^ 7 := by ring
  have hnum : (PowerSeries.X : PowerSeries ℤ) * (4 - 13 * PowerSeries.X + 258 * PowerSeries.X ^ 2 -
        1087 * PowerSeries.X ^ 3 + 1318 * PowerSeries.X ^ 4 + 444 * PowerSeries.X ^ 5 -
        2040 * PowerSeries.X ^ 6 + 1536 * PowerSeries.X ^ 7 - 384 * PowerSeries.X ^ 8) =
      PowerSeries.C 4 * PowerSeries.X ^ 1 - PowerSeries.C 13 * PowerSeries.X ^ 2 +
        PowerSeries.C 258 * PowerSeries.X ^ 3 - PowerSeries.C 1087 * PowerSeries.X ^ 4 +
        PowerSeries.C 1318 * PowerSeries.X ^ 5 + PowerSeries.C 444 * PowerSeries.X ^ 6 -
        PowerSeries.C 2040 * PowerSeries.X ^ 7 + PowerSeries.C 1536 * PowerSeries.X ^ 8 -
        PowerSeries.C 384 * PowerSeries.X ^ 9 := by
    simp only [map_ofNat, pow_one]; ring
  rw [hden, hnum]
  ext n
  have hlhs : PowerSeries.coeff n (gf * (1 - 12 * PowerSeries.X + 58 * PowerSeries.X ^ 2 -
      148 * PowerSeries.X ^ 3 + 217 * PowerSeries.X ^ 4 - 184 * PowerSeries.X ^ 5 +
      84 * PowerSeries.X ^ 6 - 16 * PowerSeries.X ^ 7)) =
      PowerSeries.coeff n gf -
      12 * (if 1 ≤ n then PowerSeries.coeff (n - 1) gf else 0) +
      58 * (if 2 ≤ n then PowerSeries.coeff (n - 2) gf else 0) -
      148 * (if 3 ≤ n then PowerSeries.coeff (n - 3) gf else 0) +
      217 * (if 4 ≤ n then PowerSeries.coeff (n - 4) gf else 0) -
      184 * (if 5 ≤ n then PowerSeries.coeff (n - 5) gf else 0) +
      84 * (if 6 ≤ n then PowerSeries.coeff (n - 6) gf else 0) -
      16 * (if 7 ≤ n then PowerSeries.coeff (n - 7) gf else 0) := by
    have hexp : gf * (1 - 12 * PowerSeries.X + 58 * PowerSeries.X ^ 2 -
        148 * PowerSeries.X ^ 3 + 217 * PowerSeries.X ^ 4 - 184 * PowerSeries.X ^ 5 +
        84 * PowerSeries.X ^ 6 - 16 * PowerSeries.X ^ 7) =
        gf - PowerSeries.C 12 * (gf * PowerSeries.X ^ 1) +
        PowerSeries.C 58 * (gf * PowerSeries.X ^ 2) -
        PowerSeries.C 148 * (gf * PowerSeries.X ^ 3) +
        PowerSeries.C 217 * (gf * PowerSeries.X ^ 4) -
        PowerSeries.C 184 * (gf * PowerSeries.X ^ 5) +
        PowerSeries.C 84 * (gf * PowerSeries.X ^ 6) -
        PowerSeries.C 16 * (gf * PowerSeries.X ^ 7) := by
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
  | 8 => simp [hgfpos, a_one, a_two, a_three, a_four, a_five, a_six, a_seven, a_eight]
  | 9 => simp [hgfpos, a_two, a_three, a_four, a_five, a_six, a_seven, a_eight, a_nine]
  | k + 10 =>
    have hrec := a_rec (k + 10) (by omega)
    simp only [show 1 ≤ k + 10 by omega, show 2 ≤ k + 10 by omega, show 3 ≤ k + 10 by omega,
      show 4 ≤ k + 10 by omega, show 5 ≤ k + 10 by omega, show 6 ≤ k + 10 by omega,
      show 7 ≤ k + 10 by omega, show k + 10 ≠ 1 by omega, show k + 10 ≠ 2 by omega,
      show k + 10 ≠ 3 by omega, show k + 10 ≠ 4 by omega, show k + 10 ≠ 5 by omega,
      show k + 10 ≠ 6 by omega, show k + 10 ≠ 7 by omega, show k + 10 ≠ 8 by omega,
      show k + 10 ≠ 9 by omega, ↓reduceIte]
    rw [hgfpos (k + 10) (by omega), hgfpos (k + 10 - 1) (by omega),
      hgfpos (k + 10 - 2) (by omega), hgfpos (k + 10 - 3) (by omega),
      hgfpos (k + 10 - 4) (by omega), hgfpos (k + 10 - 5) (by omega),
      hgfpos (k + 10 - 6) (by omega), hgfpos (k + 10 - 7) (by omega)]
    linarith

end OMA.Proof_oeis_a183878

theorem OMA.solution : type_of% @OMA.S_oeis_a183878.main :=
  ⟨OMA.Proof_oeis_a183878.a_one,
   OMA.Proof_oeis_a183878.a_two,
   OMA.Proof_oeis_a183878.a_closed,
   OMA.Proof_oeis_a183878.a_rec,
   OMA.Proof_oeis_a183878.gf_eq⟩
