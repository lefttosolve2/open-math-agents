import OMAStatements.S_mo_328751

namespace OMA.P_mo_328751

open OMA.S_mo_328751

private lemma radicalInverse_zero (b : ℕ) : radicalInverse b 0 = 0 := by
  unfold radicalInverse
  simp

private lemma radicalInverse_eq {b n : ℕ} (hb : 2 ≤ b) (hn : n ≠ 0) :
    radicalInverse b n =
      ((n % b : ℕ) : ℝ) / (b : ℝ) + radicalInverse b (n / b) / (b : ℝ) := by
  conv_lhs => unfold radicalInverse
  simp [hb, hn]

private lemma radicalInverse_mul_add {b q d : ℕ} (hb : 2 ≤ b) (hd : d < b) :
    radicalInverse b (q * b + d) = ((d : ℝ) + radicalInverse b q) / (b : ℝ) := by
  have hbpos : 0 < b := by omega
  by_cases h0 : q * b + d = 0
  · have hq : q = 0 := by nlinarith
    have hd0 : d = 0 := by omega
    subst hq; subst hd0
    simp [radicalInverse_zero]
  · rw [radicalInverse_eq hb h0]
    have hmod : (q * b + d) % b = d := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd]
    have hdiv : (q * b + d) / b = q := by
      rw [mul_comm q b, Nat.mul_add_div hbpos, Nat.div_eq_of_lt hd, add_zero]
    rw [hmod, hdiv, add_div]

private lemma radicalInverse_nonneg (b : ℕ) : ∀ n : ℕ, 0 ≤ radicalInverse b n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hb : 2 ≤ b
    · by_cases hn : n = 0
      · subst hn; rw [radicalInverse_zero]
      · rw [radicalInverse_eq hb hn]
        have hlt : n / b < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
        have h1 : (0 : ℝ) ≤ ((n % b : ℕ) : ℝ) / (b : ℝ) := by positivity
        have h2 : (0 : ℝ) ≤ radicalInverse b (n / b) / (b : ℝ) :=
          div_nonneg (ih (n / b) hlt) (by positivity)
        linarith
    · unfold radicalInverse
      simp [hb]

private lemma radicalInverse_lt_one {b : ℕ} (hb : 2 ≤ b) :
    ∀ n : ℕ, radicalInverse b n < 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; rw [radicalInverse_zero]; norm_num
    · rw [radicalInverse_eq hb hn]
      have hlt : n / b < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
      have hih : radicalInverse b (n / b) < 1 := ih (n / b) hlt
      have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
      have hmod : n % b + 1 ≤ b := Nat.mod_lt n (by omega)
      have hmodR : ((n % b : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hmod
      rw [← add_div, div_lt_one hbpos]
      linarith

private lemma radicalInverse_eq_zero_iff {b : ℕ} (hb : 2 ≤ b) :
    ∀ n : ℕ, radicalInverse b n = 0 ↔ n = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    constructor
    · intro h
      by_contra hn
      rw [radicalInverse_eq hb hn] at h
      have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
      have h1 : (0 : ℝ) ≤ ((n % b : ℕ) : ℝ) / (b : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ radicalInverse b (n / b) / (b : ℝ) :=
        div_nonneg (radicalInverse_nonneg b (n / b)) (by positivity)
      have h1z : ((n % b : ℕ) : ℝ) / (b : ℝ) = 0 := by linarith
      have h2z : radicalInverse b (n / b) / (b : ℝ) = 0 := by linarith
      have hmod0 : n % b = 0 := by
        have : ((n % b : ℕ) : ℝ) = 0 := (div_eq_zero_iff.mp h1z).resolve_right (ne_of_gt hbpos)
        exact_mod_cast this
      have hdiv0 : n / b = 0 := by
        have hlt : n / b < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
        have : radicalInverse b (n / b) = 0 :=
          (div_eq_zero_iff.mp h2z).resolve_right (ne_of_gt hbpos)
        exact (ih (n / b) hlt).mp this
      have hrec : n = b * (n / b) + n % b := (Nat.div_add_mod n b).symm
      rw [hdiv0, hmod0] at hrec
      simp at hrec
      exact hn hrec
    · intro hn; subst hn; exact radicalInverse_zero b

private lemma radicalInverse_injective {b : ℕ} (hb : 2 ≤ b) :
    Function.Injective (radicalInverse b) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m hm
    by_cases hn : n = 0
    · subst hn
      rw [radicalInverse_zero] at hm
      exact ((radicalInverse_eq_zero_iff hb m).mp hm.symm).symm
    · have hm0 : m ≠ 0 := by
        intro h
        subst h
        rw [radicalInverse_zero] at hm
        exact hn ((radicalInverse_eq_zero_iff hb n).mp hm)
      rw [radicalInverse_eq hb hn, radicalInverse_eq hb hm0] at hm
      have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
      have hmul : ((n % b : ℕ) : ℝ) + radicalInverse b (n / b) =
          ((m % b : ℕ) : ℝ) + radicalInverse b (m / b) := by
        have h1 : (((n % b : ℕ) : ℝ) + radicalInverse b (n / b)) / (b : ℝ) =
            (((m % b : ℕ) : ℝ) + radicalInverse b (m / b)) / (b : ℝ) := by
          simpa [add_div] using hm
        exact (div_left_inj' (ne_of_gt hbpos)).mp h1
      have hrn0 := radicalInverse_nonneg b (n / b)
      have hrn1 := radicalInverse_lt_one hb (n / b)
      have hrm0 := radicalInverse_nonneg b (m / b)
      have hrm1 := radicalInverse_lt_one hb (m / b)
      have hmod : n % b = m % b := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : ((n % b : ℕ) : ℝ) + 1 ≤ ((m % b : ℕ) : ℝ) := by exact_mod_cast hlt
          linarith
        · have hle : ((m % b : ℕ) : ℝ) + 1 ≤ ((n % b : ℕ) : ℝ) := by exact_mod_cast hgt
          linarith
      have hmodR : ((n % b : ℕ) : ℝ) = ((m % b : ℕ) : ℝ) := by exact_mod_cast hmod
      have hdiv_eq : radicalInverse b (n / b) = radicalInverse b (m / b) := by linarith
      have hdiv : n / b = m / b :=
        ih (n / b) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)) hdiv_eq
      rw [← Nat.div_add_mod n b, ← Nat.div_add_mod m b, hdiv, hmod]

private lemma part1a :
    ∀ (s : ℕ) (bases : Fin s → ℕ), 1 ≤ s → (∀ i, 2 ≤ bases i) →
      (∀ n i, 0 ≤ haltonSeq s bases n i ∧ haltonSeq s bases n i < 1) ∧
      Function.Injective (haltonSeq s bases) := by
  intro s bases hs hbases
  constructor
  · intro n i
    exact ⟨radicalInverse_nonneg (bases i) n, radicalInverse_lt_one (hbases i) n⟩
  · intro n m h
    have i0 : Fin s := ⟨0, by omega⟩
    have hi0 : radicalInverse (bases i0) n = radicalInverse (bases i0) m :=
      congr_fun h i0
    exact radicalInverse_injective (hbases i0) hi0

private lemma boxCount_comp_perm {s N : ℕ} (pts : Fin N → Fin s → ℝ)
    (σ : Equiv.Perm (Fin N)) (u : Fin s → ℝ) :
    boxCount (pts ∘ σ) u = boxCount pts u := by
  unfold boxCount
  refine Finset.card_bij (fun n _ => σ n) ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hn ⊢
    exact hn
  · intro a _ b _ h
    exact σ.injective h
  · intro m hm
    refine ⟨σ.symm m, ?_, σ.apply_symm_apply m⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hm ⊢
    simpa [σ.apply_symm_apply] using hm

private lemma part1b :
    ∀ (s N : ℕ) (pts : Fin N → Fin s → ℝ) (σ : Equiv.Perm (Fin N)),
      starDiscrepancy (pts ∘ σ) = starDiscrepancy pts := by
  intro s N pts σ
  unfold starDiscrepancy
  congr 1
  ext d
  simp [boxCount_comp_perm]

private lemma digitSum_zero (b : ℕ) : digitSum b 0 = 0 := by
  unfold digitSum
  simp

private lemma digitSum_eq {b n : ℕ} (hb : 2 ≤ b) (hn : n ≠ 0) :
    digitSum b n = n % b + digitSum b (n / b) := by
  conv_lhs => unfold digitSum
  simp [hb, hn]

private lemma digitSum_mul_add {b q r : ℕ} (hb : 2 ≤ b) (hr : r < b) :
    digitSum b (q * b + r) = digitSum b q + r := by
  have hbpos : 0 < b := by omega
  by_cases h0 : q * b + r = 0
  · have hq : q = 0 := by nlinarith
    have hr0 : r = 0 := by omega
    subst hq; subst hr0
    simp [digitSum_zero]
  · rw [digitSum_eq hb h0]
    have hmod : (q * b + r) % b = r := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
    have hdiv : (q * b + r) / b = q := by
      rw [mul_comm q b, Nat.mul_add_div hbpos, Nat.div_eq_of_lt hr, add_zero]
    rw [hmod, hdiv, add_comm]

private lemma digitSum_le_mul {b : ℕ} (hb : 2 ≤ b) :
    ∀ (m N : ℕ), N < b ^ m → digitSum b N ≤ (b - 1) * m := by
  intro m
  induction m with
  | zero =>
    intro N hN
    have hN0 : N = 0 := by simp at hN; omega
    subst hN0
    simp [digitSum_zero]
  | succ m ih =>
    intro N hN
    by_cases h0 : N = 0
    · subst h0; simp [digitSum_zero]
    · rw [digitSum_eq hb h0]
      have hdiv : N / b < b ^ m := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        simpa [pow_succ] using hN
      have h1 : digitSum b (N / b) ≤ (b - 1) * m := ih (N / b) hdiv
      have h2 : N % b ≤ b - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt N (by omega))
      have h3 : (b - 1) * (m + 1) = (b - 1) * m + (b - 1) := by ring
      omega

private noncomputable def vdcCnt (b N : ℕ) (u : ℝ) : ℕ :=
  letI := Classical.decPred (fun n : ℕ => radicalInverse b n < u)
  ((Finset.range N).filter (fun n => radicalInverse b n < u)).card

private lemma boxCount_halton1_eq (b N : ℕ) (u : Fin 1 → ℝ) :
    boxCount (fun n : Fin N => haltonSeq 1 (fun _ => b) n.val) u = vdcCnt b N (u 0) := by
  unfold boxCount vdcCnt haltonSeq
  refine Finset.card_bij (fun n _ => n.val) ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hn ⊢
    exact ⟨n.isLt, hn 0⟩
  · intro a _ b' _ h
    exact Fin.ext h
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    refine ⟨⟨m, hm.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact hm.2

private lemma vdcCnt_mul {b q : ℕ} (hb : 2 ≤ b) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    vdcCnt b (q * b) u =
      Nat.floor ((b : ℝ) * u) * q + vdcCnt b q ((b : ℝ) * u - (Nat.floor ((b : ℝ) * u) : ℝ)) := by
  set d0 : ℕ := Nat.floor ((b : ℝ) * u) with hd0_def
  set v : ℝ := (b : ℝ) * u - (d0 : ℝ) with hv_def
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hbu0 : 0 ≤ (b : ℝ) * u := mul_nonneg (by positivity) hu0
  have hd0_le : (d0 : ℝ) ≤ (b : ℝ) * u := Nat.floor_le hbu0
  have hd0_gt : (b : ℝ) * u < (d0 : ℝ) + 1 := Nat.lt_floor_add_one ((b : ℝ) * u)
  have hd0_lt : d0 < b := by
    have : (b : ℝ) * u < (b : ℝ) := by nlinarith
    exact (Nat.floor_lt hbu0).mpr this
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v < 1 := by linarith
  let _ : DecidablePred (fun n : ℕ => radicalInverse b n < u) := Classical.decPred _
  let _ : DecidablePred (fun t : ℕ => radicalInverse b t < v) := Classical.decPred _
  let _ : DecidablePred (fun p : ℕ × ℕ => p.2 < d0 ∨ (p.2 = d0 ∧ radicalInverse b p.1 < v)) :=
    Classical.decPred _
  have hbij : ((Finset.range (q * b)).filter (fun n => radicalInverse b n < u)).card =
      ((Finset.range q ×ˢ Finset.range b).filter
        (fun p => p.2 < d0 ∨ (p.2 = d0 ∧ radicalInverse b p.1 < v))).card := by
    refine Finset.card_bij (fun n _ => (n / b, n % b)) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hn ⊢
      refine ⟨⟨(Nat.div_lt_iff_lt_mul (by omega)).mpr hn.1, Nat.mod_lt n (by omega)⟩, ?_⟩
      have hdecomp : (n / b) * b + n % b = n := by
        rw [mul_comm]; exact Nat.div_add_mod n b
      have hrad : radicalInverse b n =
          ((n % b : ℕ) : ℝ) / (b : ℝ) + radicalInverse b (n / b) / (b : ℝ) := by
        conv_lhs => rw [← hdecomp]
        rw [radicalInverse_mul_add hb (Nat.mod_lt n (by omega)), add_div]
      have hlt' : ((n % b : ℕ) : ℝ) + radicalInverse b (n / b) < (d0 : ℝ) + v := by
        have : (((n % b : ℕ) : ℝ) + radicalInverse b (n / b)) / (b : ℝ) < u := by
          simpa [add_div] using hrad ▸ hn.2
        have hmul := (div_lt_iff₀ hbpos).mp this
        linarith
      have hr0 := radicalInverse_nonneg b (n / b)
      have hr1 := radicalInverse_lt_one hb (n / b)
      rcases lt_trichotomy (n % b) d0 with hlt | heq | hgt
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, ?_⟩
        have : ((n % b : ℕ) : ℝ) = (d0 : ℝ) := by exact_mod_cast heq
        linarith
      · exfalso
        have hle : (d0 : ℝ) + 1 ≤ ((n % b : ℕ) : ℝ) := by exact_mod_cast hgt
        linarith
    · intro a _ c _ h
      have h1 : a / b = c / b := congr_arg Prod.fst h
      have h2 : a % b = c % b := congr_arg Prod.snd h
      rw [← Nat.div_add_mod a b, ← Nat.div_add_mod c b, h1, h2]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨p.1 * b + p.2, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨by nlinarith, ?_⟩
        rw [radicalInverse_mul_add hb hp.1.2, div_lt_iff₀ hbpos]
        have hr1 := radicalInverse_lt_one hb p.1
        rcases hp.2 with hlt | ⟨heq, hrv⟩
        · have hle : (p.2 : ℝ) + 1 ≤ (d0 : ℝ) := by exact_mod_cast hlt
          linarith
        · have : (p.2 : ℝ) = (d0 : ℝ) := by exact_mod_cast heq
          linarith
      · ext
        · dsimp
          rw [mul_comm p.1 b, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp.1.2, add_zero]
        · dsimp
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp.1.2]
  have hsplit : ((Finset.range q ×ˢ Finset.range b).filter
      (fun p => p.2 < d0 ∨ (p.2 = d0 ∧ radicalInverse b p.1 < v))) =
      (Finset.range q ×ˢ Finset.range d0) ∪
      (((Finset.range q).filter (fun t => radicalInverse b t < v)) ×ˢ {d0}) := by
    ext ⟨t, d⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨ht, _⟩, hlt | ⟨rfl, htv⟩⟩
      · exact Or.inl ⟨ht, hlt⟩
      · exact Or.inr ⟨⟨ht, htv⟩, rfl⟩
    · rintro (⟨ht, hlt⟩ | ⟨⟨ht, htv⟩, rfl⟩)
      · exact ⟨⟨ht, lt_trans hlt hd0_lt⟩, Or.inl hlt⟩
      · exact ⟨⟨ht, hd0_lt⟩, Or.inr ⟨rfl, htv⟩⟩
  have hdisj : Disjoint (Finset.range q ×ˢ Finset.range d0)
      (((Finset.range q).filter (fun t => radicalInverse b t < v)) ×ˢ {d0}) := by
    rw [Finset.disjoint_left]
    rintro ⟨t, d⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_singleton] at h1 h2
    omega
  unfold vdcCnt
  rw [hbij, hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
    Finset.card_range, Finset.card_range, Finset.card_singleton, mul_one, mul_comm q d0]

private lemma vdcCnt_add_le {b m r : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |((vdcCnt b (m + r) u : ℝ) - ((m + r : ℕ) : ℝ) * u) -
      ((vdcCnt b m u : ℝ) - (m : ℝ) * u)| ≤ (r : ℝ) := by
  let _ : DecidablePred (fun n : ℕ => radicalInverse b n < u) := Classical.decPred _
  set tail := (Finset.range (m + r)).filter (fun n => m ≤ n)
  have hrange : Finset.range (m + r) = Finset.range m ∪ tail := by
    ext x
    simp only [tail, Finset.mem_range, Finset.mem_union, Finset.mem_filter]
    omega
  have hdisj : Disjoint (Finset.range m) tail := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [tail, Finset.mem_range, Finset.mem_filter] at h1 h2
    omega
  have htail_card : tail.card = r := by
    have hsum := congr_arg Finset.card hrange
    rw [Finset.card_range, Finset.card_union_of_disjoint hdisj, Finset.card_range] at hsum
    omega
  have hcard : vdcCnt b (m + r) u =
      vdcCnt b m u + (tail.filter (fun n => radicalInverse b n < u)).card := by
    unfold vdcCnt
    rw [hrange, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  set e : ℕ := (tail.filter (fun n => radicalInverse b n < u)).card
  have he_le : e ≤ r := by
    calc e ≤ tail.card := Finset.card_filter_le _ _
      _ = r := htail_card
  have heR : (e : ℝ) ≤ (r : ℝ) := by exact_mod_cast he_le
  have hdiff : ((vdcCnt b (m + r) u : ℝ) - ((m + r : ℕ) : ℝ) * u) -
      ((vdcCnt b m u : ℝ) - (m : ℝ) * u) = (e : ℝ) - (r : ℝ) * u := by
    rw [hcard]
    push_cast
    ring
  rw [hdiff, abs_le]
  constructor
  · have : (0 : ℝ) ≤ (e : ℝ) := by positivity
    nlinarith
  · have : (0 : ℝ) ≤ (r : ℝ) * u := mul_nonneg (by positivity) hu0
    linarith

private lemma vdcCnt_error_le {b : ℕ} (hb : 2 ≤ b) :
    ∀ (N : ℕ) (u : ℝ), 0 ≤ u → u ≤ 1 →
      |(vdcCnt b N u : ℝ) - (N : ℝ) * u| ≤ (digitSum b N : ℝ) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro u hu0 hu1
    by_cases h0 : N = 0
    · subst h0
      have : vdcCnt b 0 u = 0 := by unfold vdcCnt; simp
      rw [this, digitSum_zero]
      simp
    · by_cases hu_eq : u = 1
      · subst hu_eq
        have hall : vdcCnt b N 1 = N := by
          unfold vdcCnt
          have : (Finset.range N).filter (fun n => radicalInverse b n < 1) = Finset.range N := by
            rw [Finset.filter_eq_self]
            intro n _
            exact radicalInverse_lt_one hb n
          rw [this, Finset.card_range]
        rw [hall]
        simp
      · have hu_lt : u < 1 := lt_of_le_of_ne hu1 hu_eq
        set q := N / b
        set r := N % b
        have hdecomp : q * b + r = N := by rw [mul_comm]; exact Nat.div_add_mod N b
        have hr_lt : r < b := Nat.mod_lt N (by omega)
        have hq_lt : q < N := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)
        have h1 := vdcCnt_add_le (b := b) (m := q * b) (r := r) hu0 hu1
        rw [hdecomp] at h1
        have hmul := vdcCnt_mul hb (q := q) hu0 hu_lt
        set d0 := Nat.floor ((b : ℝ) * u)
        set v := (b : ℝ) * u - (d0 : ℝ)
        have hbu0 : 0 ≤ (b : ℝ) * u := mul_nonneg (by positivity) hu0
        have hv0 : 0 ≤ v := by linarith [Nat.floor_le hbu0]
        have hv1 : v ≤ 1 := by linarith [Nat.lt_floor_add_one ((b : ℝ) * u)]
        have hih := ih q hq_lt v hv0 hv1
        have hshift : (vdcCnt b (q * b) u : ℝ) - ((q * b : ℕ) : ℝ) * u =
            (vdcCnt b q v : ℝ) - (q : ℝ) * v := by
          rw [hmul]
          push_cast
          dsimp [v]
          ring
        have hds : digitSum b N = digitSum b q + r := by
          rw [← hdecomp, digitSum_mul_add hb hr_lt]
        have hdsR : (digitSum b N : ℝ) = (digitSum b q : ℝ) + (r : ℝ) := by exact_mod_cast hds
        rw [hdsR]
        calc |(vdcCnt b N u : ℝ) - (N : ℝ) * u|
            = |((vdcCnt b N u : ℝ) - (N : ℝ) * u -
                ((vdcCnt b (q * b) u : ℝ) - ((q * b : ℕ) : ℝ) * u)) +
                ((vdcCnt b (q * b) u : ℝ) - ((q * b : ℕ) : ℝ) * u)| := by ring_nf
          _ ≤ |(vdcCnt b N u : ℝ) - (N : ℝ) * u -
                ((vdcCnt b (q * b) u : ℝ) - ((q * b : ℕ) : ℝ) * u)| +
              |(vdcCnt b (q * b) u : ℝ) - ((q * b : ℕ) : ℝ) * u| := abs_add_le _ _
          _ ≤ (r : ℝ) + |(vdcCnt b (q * b) u : ℝ) - ((q * b : ℕ) : ℝ) * u| := by linarith
          _ = (r : ℝ) + |(vdcCnt b q v : ℝ) - (q : ℝ) * v| := by rw [hshift]
          _ ≤ (r : ℝ) + (digitSum b q : ℝ) := by linarith
          _ = (digitSum b q : ℝ) + (r : ℝ) := by ring

private lemma starDiscrepancy_nonempty {s N : ℕ} (pts : Fin N → Fin s → ℝ) :
    { d : ℝ | ∃ u : Fin s → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      d = |(boxCount pts u : ℝ) / (N : ℝ) - ∏ i : Fin s, u i| }.Nonempty := by
  refine ⟨|(boxCount pts (fun _ => 0) : ℝ) / (N : ℝ) - ∏ _i : Fin s, (0 : ℝ)|,
    fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, rfl⟩

private lemma part2 :
    ∀ (b N : ℕ), 2 ≤ b → 1 ≤ N →
      starDiscrepancy (fun n : Fin N => haltonSeq 1 (fun _ => b) n.val) ≤
        (digitSum b N : ℝ) / (N : ℝ) ∧
      ∀ m : ℕ, N < b ^ m → digitSum b N ≤ (b - 1) * m := by
  intro b N hb hN
  refine ⟨?_, fun m hm => digitSum_le_mul hb m N hm⟩
  unfold starDiscrepancy
  refine csSup_le (starDiscrepancy_nonempty _) ?_
  rintro d ⟨u, hu, rfl⟩
  rw [boxCount_halton1_eq]
  have hprod : (∏ i : Fin 1, u i) = u 0 := by simp
  rw [hprod]
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have herr := vdcCnt_error_le hb N (u 0) (hu 0).1 (hu 0).2
  have hdiv : (vdcCnt b N (u 0) : ℝ) / (N : ℝ) - u 0 =
      ((vdcCnt b N (u 0) : ℝ) - (N : ℝ) * u 0) / (N : ℝ) := by
    field_simp
  rw [hdiv, abs_div, abs_of_pos hNpos]
  exact div_le_div_of_nonneg_right herr (le_of_lt hNpos)

private lemma filter_lt_eq_range {N : ℕ} {x : ℝ} :
    ∀ (S : Finset ℕ), S = (Finset.range N).filter (fun n : ℕ => (n : ℝ) < x) →
      S = Finset.range S.card := by
  intro S hS
  have hdown : ∀ a b : ℕ, a < b → b ∈ S → a ∈ S := by
    intro a b hab hb
    rw [hS] at hb ⊢
    simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢
    exact ⟨lt_trans hab hb.1, lt_trans (by exact_mod_cast hab) hb.2⟩
  by_contra hne
  have hsub : ¬ (S ⊆ Finset.range S.card) := by
    intro h
    exact hne (Finset.eq_of_subset_of_card_le h (by simp))
  rw [Finset.not_subset] at hsub
  rcases hsub with ⟨b, hbS, hbnot⟩
  simp only [Finset.mem_range, not_lt] at hbnot
  have hsub2 : Finset.range (b + 1) ⊆ S := by
    intro a ha
    simp only [Finset.mem_range] at ha
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ ha) with hlt | rfl
    · exact hdown a b hlt hbS
    · exact hbS
  have hcard := Finset.card_le_card hsub2
  rw [Finset.card_range] at hcard
  omega

private lemma part4 :
    ∀ (N : ℕ), 1 ≤ N →
      starDiscrepancy (fun n : Fin N => fun _ : Fin 1 => (n.val : ℝ) / (N : ℝ)) =
        1 / (N : ℝ) := by
  intro N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set pts : Fin N → Fin 1 → ℝ := fun n _ => (n.val : ℝ) / (N : ℝ)
  set D : Set ℝ := { d : ℝ | ∃ u : Fin 1 → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
    d = |(boxCount pts u : ℝ) / (N : ℝ) - ∏ i : Fin 1, u i| }
  have hne : D.Nonempty := starDiscrepancy_nonempty pts
  have hle : ∀ d ∈ D, d ≤ 1 / (N : ℝ) := by
    rintro d ⟨u, hu, rfl⟩
    have hprod : (∏ i : Fin 1, u i) = u 0 := by simp
    rw [hprod]
    let _ : DecidablePred (fun n : ℕ => (n : ℝ) < (N : ℝ) * u 0) := Classical.decPred _
    set S : Finset ℕ := (Finset.range N).filter (fun n : ℕ => (n : ℝ) < (N : ℝ) * u 0)
    have hbc : boxCount pts u = S.card := by
      unfold boxCount
      refine Finset.card_bij (fun n _ => n.val) ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
        simp only [S, Finset.mem_filter, Finset.mem_range]
        refine ⟨n.isLt, ?_⟩
        have h0 := hn 0
        dsimp [pts] at h0
        have := (div_lt_iff₀ hNpos).mp h0
        linarith
      · intro a _ b _ h; exact Fin.ext h
      · intro m hm
        simp only [S, Finset.mem_filter, Finset.mem_range] at hm
        refine ⟨⟨m, hm.1⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        dsimp [pts]
        rw [div_lt_iff₀ hNpos]
        linarith
    rw [hbc]
    set c : ℕ := S.card with hc_def
    have hS_eq : S = Finset.range c := filter_lt_eq_range S rfl
    have hNu0 := mul_nonneg (le_of_lt hNpos) (hu 0).1
    have hNu1 : (N : ℝ) * u 0 ≤ (N : ℝ) := by nlinarith [(hu 0).2]
    by_cases hc0 : c = 0
    · rw [hc0]
      have h0not : (0 : ℕ) ∉ S := by rw [hS_eq, hc0]; simp
      simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_lt] at h0not
      have hu0z : (N : ℝ) * u 0 ≤ 0 := by
        simpa using h0not (by omega)
      have hu0_eq : u 0 = 0 := by nlinarith
      rw [hu0_eq]
      simp
    · have hc_ge : 1 ≤ c := Nat.pos_of_ne_zero hc0
      have hcm1_mem : c - 1 ∈ S := by
        rw [hS_eq, Finset.mem_range]; omega
      simp only [S, Finset.mem_filter, Finset.mem_range] at hcm1_mem
      have hlow : (c : ℝ) - 1 < (N : ℝ) * u 0 := by
        have hcast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
          rw [Nat.cast_sub hc_ge, Nat.cast_one]
        linarith [hcm1_mem.2]
      have hhigh : (N : ℝ) * u 0 ≤ (c : ℝ) := by
        by_cases hlt : c < N
        · have hcnot : c ∉ S := by rw [hS_eq, Finset.mem_range]; omega
          simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_lt] at hcnot
          exact hcnot hlt
        · have hleN : c ≤ N := by
            calc c ≤ (Finset.range N).card := Finset.card_filter_le _ _
              _ = N := Finset.card_range N
          have hEq : c = N := by omega
          rw [hEq]; exact hNu1
      have hdiv : (S.card : ℝ) / (N : ℝ) - u 0 =
          ((S.card : ℝ) - (N : ℝ) * u 0) / (N : ℝ) := by field_simp
      rw [hdiv, abs_div, abs_of_pos hNpos]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hNpos)
      rw [abs_le]
      constructor <;> linarith
  have hbdd : BddAbove D := ⟨1 / (N : ℝ), hle⟩
  change sSup D = 1 / (N : ℝ)
  apply le_antisymm
  · exact csSup_le hne hle
  · by_contra hlt
    push Not at hlt
    set ε : ℝ := 1 / (N : ℝ) - sSup D
    have hε : 0 < ε := by linarith
    set t : ℝ := min (1 / (2 * (N : ℝ))) (ε / 2)
    have ht0 : 0 < t := lt_min (by positivity) (by linarith)
    have ht1 : t ≤ 1 := by
      calc t ≤ 1 / (2 * (N : ℝ)) := min_le_left _ _
        _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
    have htN : t < 1 / (N : ℝ) := by
      calc t ≤ 1 / (2 * (N : ℝ)) := min_le_left _ _
        _ < 1 / (N : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) hNpos]
          linarith
    have hcount1 : boxCount pts (fun _ => t) = 1 := by
      unfold boxCount
      trans ({⟨0, by omega⟩} : Finset (Fin N)).card
      · congr 1
        ext n
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          have h0 := h 0
          dsimp [pts] at h0
          apply Fin.ext
          by_contra hn0
          have h1le : (1 : ℝ) ≤ (n.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
          have hge : 1 / (N : ℝ) ≤ (n.val : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right h1le (le_of_lt hNpos)
          linarith
        · rintro rfl i
          dsimp [pts]
          simpa using ht0
      · exact Finset.card_singleton _
    have hmem : |(boxCount pts (fun _ => t) : ℝ) / (N : ℝ) - ∏ _i : Fin 1, t| ∈ D :=
      ⟨fun _ => t, fun _ => ⟨le_of_lt ht0, ht1⟩, rfl⟩
    have hsup := le_csSup hbdd hmem
    rw [hcount1] at hsup
    simp only [Nat.cast_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at hsup
    rw [abs_of_pos (by linarith)] at hsup
    have ht_le_eps : t ≤ ε / 2 := min_le_right _ _
    linarith

private def revDigits (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (n % b) * b ^ k + revDigits b k (n / b)

private lemma revDigits_lt {b : ℕ} (hb : 2 ≤ b) :
    ∀ (k n : ℕ), revDigits b k n < b ^ k := by
  intro k
  induction k with
  | zero => intro n; simp [revDigits]
  | succ k ih =>
    intro n
    rw [revDigits]
    have h1 : n % b ≤ b - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt n (by omega))
    have h2 : revDigits b k (n / b) < b ^ k := ih (n / b)
    have h3 : (n % b) * b ^ k ≤ (b - 1) * b ^ k := Nat.mul_le_mul_right _ h1
    have h4 : (b - 1) * b ^ k + b ^ k = b ^ (k + 1) := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * b ^ k + b ^ k = (b - 1 + 1) * b ^ k := by ring
        _ = b * b ^ k := by rw [this]
        _ = b ^ (k + 1) := by rw [pow_succ']
    omega

private lemma revDigits_mul_pow_add {b : ℕ} (hb : 2 ≤ b) :
    ∀ (k q r : ℕ), q < b → r < b ^ k →
      revDigits b (k + 1) (q * b ^ k + r) = revDigits b k r * b + q := by
  intro k
  induction k with
  | zero =>
    intro q r hq hr
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0
    simp [revDigits, Nat.mod_eq_of_lt hq]
  | succ k ih =>
    intro q r hq hr
    rw [revDigits]
    have hpow : b ^ (k + 1) = b ^ k * b := pow_succ b k
    have hmod : (q * b ^ (k + 1) + r) % b = r % b := by
      rw [hpow, ← mul_assoc, Nat.mul_add_mod_self_right]
    have hdiv : (q * b ^ (k + 1) + r) / b = q * b ^ k + r / b := by
      rw [hpow, ← mul_assoc, mul_comm (q * b ^ k) b, Nat.mul_add_div (by omega)]
    have hrdiv : r / b < b ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [pow_succ] using hr
    rw [hmod, hdiv, ih q (r / b) hq hrdiv]
    conv_rhs => rw [revDigits]
    ring

private lemma revDigits_involutive {b : ℕ} (hb : 2 ≤ b) :
    ∀ (k n : ℕ), n < b ^ k → revDigits b k (revDigits b k n) = n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; rfl
  | succ k ih =>
    intro n hn
    have hdiv : n / b < b ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [pow_succ] using hn
    conv_lhs => arg 3; rw [revDigits]
    rw [revDigits_mul_pow_add hb k (n % b) (revDigits b k (n / b))
      (Nat.mod_lt n (by omega)) (revDigits_lt hb k (n / b))]
    rw [ih (n / b) hdiv]
    rw [mul_comm]
    exact Nat.div_add_mod n b

private lemma radicalInverse_eq_revDigits {b : ℕ} (hb : 2 ≤ b) :
    ∀ (k n : ℕ), n < b ^ k →
      radicalInverse b n = (revDigits b k n : ℝ) / ((b ^ k : ℕ) : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0
    simp [radicalInverse_zero, revDigits]
  | succ k ih =>
    intro n hn
    have hdiv : n / b < b ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [pow_succ] using hn
    have hdecomp : (n / b) * b + n % b = n := by
      rw [mul_comm]; exact Nat.div_add_mod n b
    conv_lhs => rw [← hdecomp]
    rw [radicalInverse_mul_add hb (Nat.mod_lt n (by omega))]
    rw [ih (n / b) hdiv]
    rw [revDigits]
    have hbne : (b : ℝ) ≠ 0 := by positivity
    have hbkne : ((b ^ k : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hbne, hbkne]
    ring

private lemma radicalInverse_shift {b : ℕ} (hb : 2 ≤ b) :
    ∀ (k a m : ℕ), m < b ^ k →
      radicalInverse b (a * b ^ k + m) =
        radicalInverse b m + radicalInverse b a / ((b ^ k : ℕ) : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro a m hm
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    simp [radicalInverse_zero]
  | succ k ih =>
    intro a m hm
    have hmdiv : m / b < b ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [pow_succ] using hm
    have hpow : b ^ (k + 1) = b ^ k * b := pow_succ b k
    have hdecomp : (a * b ^ k + m / b) * b + m % b = a * b ^ (k + 1) + m := by
      have hmrec : (m / b) * b + m % b = m := by rw [mul_comm]; exact Nat.div_add_mod m b
      rw [hpow]
      linarith
    rw [← hdecomp, radicalInverse_mul_add hb (Nat.mod_lt m (by omega))]
    rw [ih a (m / b) hmdiv]
    have hmdecomp : (m / b) * b + m % b = m := by rw [mul_comm]; exact Nat.div_add_mod m b
    have hradm : radicalInverse b m = ((m % b : ℕ) : ℝ) / (b : ℝ) +
        radicalInverse b (m / b) / (b : ℝ) := by
      conv_lhs => rw [← hmdecomp]
      rw [radicalInverse_mul_add hb (Nat.mod_lt m (by omega)), add_div]
    rw [hradm]
    have hbne : (b : ℝ) ≠ 0 := by positivity
    have hbkne : ((b ^ k : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hbne, hbkne]
    ring

private lemma part3 :
    ∀ (b k : ℕ), 2 ≤ b →
      starDiscrepancy (fun n : Fin (b ^ k) => haltonSeq 1 (fun _ => b) n.val) =
        1 / ((b ^ k : ℕ) : ℝ) := by
  intro b k hb
  let σ : Equiv.Perm (Fin (b ^ k)) :=
    { toFun := fun n => ⟨revDigits b k n.val, revDigits_lt hb k n.val⟩
      invFun := fun n => ⟨revDigits b k n.val, revDigits_lt hb k n.val⟩
      left_inv := fun n => Fin.ext (revDigits_involutive hb k n.val n.isLt)
      right_inv := fun n => Fin.ext (revDigits_involutive hb k n.val n.isLt) }
  have hcomp : (fun n : Fin (b ^ k) => haltonSeq 1 (fun _ => b) n.val) =
      (fun n : Fin (b ^ k) => fun _ : Fin 1 => (n.val : ℝ) / ((b ^ k : ℕ) : ℝ)) ∘ σ := by
    ext n i
    dsimp [haltonSeq, σ]
    exact radicalInverse_eq_revDigits hb k n.val n.isLt
  rw [hcomp, part1b]
  exact part4 (b ^ k) (Nat.one_le_pow k b (by omega))

private lemma part5 :
    ∀ (b k r a c : ℕ), 2 ≤ b → r ≤ k → a < b ^ r → c < b ^ (k - r) →
      ∃! n : Fin (b ^ k),
        (a : ℝ) / ((b ^ r : ℕ) : ℝ) ≤ hammersley2D b (b ^ k) n 0 ∧
        hammersley2D b (b ^ k) n 0 < ((a + 1 : ℕ) : ℝ) / ((b ^ r : ℕ) : ℝ) ∧
        (c : ℝ) / ((b ^ (k - r) : ℕ) : ℝ) ≤ hammersley2D b (b ^ k) n 1 ∧
        hammersley2D b (b ^ k) n 1 < ((c + 1 : ℕ) : ℝ) / ((b ^ (k - r) : ℕ) : ℝ) := by
  intro b k r a c hb hr ha hc
  have hpow : b ^ r * b ^ (k - r) = b ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  have hpowR : ((b ^ r : ℕ) : ℝ) * ((b ^ (k - r) : ℕ) : ℝ) = ((b ^ k : ℕ) : ℝ) := by
    exact_mod_cast hpow
  have hbr_pos : (0 : ℝ) < ((b ^ r : ℕ) : ℝ) := by positivity
  have hbkr_pos : (0 : ℝ) < ((b ^ (k - r) : ℕ) : ℝ) := by positivity
  have hbk_pos : (0 : ℝ) < ((b ^ k : ℕ) : ℝ) := by positivity
  set m0 : ℕ := revDigits b (k - r) c
  have hm0_lt : m0 < b ^ (k - r) := revDigits_lt hb (k - r) c
  have hn0_lt : a * b ^ (k - r) + m0 < b ^ k := by
    have h1 : (a + 1) * b ^ (k - r) ≤ b ^ r * b ^ (k - r) := Nat.mul_le_mul_right _ ha
    rw [hpow] at h1
    nlinarith
  refine ⟨⟨a * b ^ (k - r) + m0, hn0_lt⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [hammersley2D]
      rw [div_le_div_iff₀ hbr_pos hbk_pos, ← hpowR]
      have hm0_nn : (0 : ℝ) ≤ (m0 : ℝ) := by positivity
      have hcast : ((a * b ^ (k - r) + m0 : ℕ) : ℝ) =
          (a : ℝ) * ((b ^ (k - r) : ℕ) : ℝ) + (m0 : ℝ) := by push_cast; ring
      rw [hcast]
      nlinarith
    · dsimp [hammersley2D]
      rw [div_lt_div_iff₀ hbk_pos hbr_pos, ← hpowR]
      have hm0R : (m0 : ℝ) < ((b ^ (k - r) : ℕ) : ℝ) := by exact_mod_cast hm0_lt
      have hcast : ((a * b ^ (k - r) + m0 : ℕ) : ℝ) =
          (a : ℝ) * ((b ^ (k - r) : ℕ) : ℝ) + (m0 : ℝ) := by push_cast; ring
      have ha1 : ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by push_cast; ring
      rw [hcast, ha1]
      nlinarith
    · dsimp [hammersley2D]
      rw [radicalInverse_shift hb (k - r) a m0 hm0_lt,
        radicalInverse_eq_revDigits hb (k - r) m0 hm0_lt,
        revDigits_involutive hb (k - r) c hc, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hbkr_pos)
      linarith [radicalInverse_nonneg b a]
    · dsimp [hammersley2D]
      rw [radicalInverse_shift hb (k - r) a m0 hm0_lt,
        radicalInverse_eq_revDigits hb (k - r) m0 hm0_lt,
        revDigits_involutive hb (k - r) c hc, ← add_div]
      refine div_lt_div_of_pos_right ?_ hbkr_pos
      push_cast
      linarith [radicalInverse_lt_one hb a]
  · rintro ⟨n, hn⟩ ⟨h0l, h0u, h1l, h1u⟩
    dsimp [hammersley2D] at h0l h0u h1l h1u
    rw [div_le_div_iff₀ hbr_pos hbk_pos, ← hpowR] at h0l
    rw [div_lt_div_iff₀ hbk_pos hbr_pos, ← hpowR] at h0u
    have hnl : a * b ^ (k - r) ≤ n := by
      have : (a : ℝ) * ((b ^ (k - r) : ℕ) : ℝ) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast this
    have hnu : n < (a + 1) * b ^ (k - r) := by
      have ha1 : ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by push_cast; ring
      rw [ha1] at h0u
      have : (n : ℝ) < ((a + 1 : ℕ) : ℝ) * ((b ^ (k - r) : ℕ) : ℝ) := by rw [ha1]; nlinarith
      exact_mod_cast this
    set m : ℕ := n - a * b ^ (k - r)
    have hn_eq : n = a * b ^ (k - r) + m := by omega
    have hm_lt : m < b ^ (k - r) := by nlinarith
    rw [hn_eq, radicalInverse_shift hb (k - r) a m hm_lt,
      radicalInverse_eq_revDigits hb (k - r) m hm_lt, ← add_div] at h1l h1u
    have h1l' : (c : ℝ) ≤ (revDigits b (k - r) m : ℝ) + radicalInverse b a :=
      (div_le_div_iff_of_pos_right hbkr_pos).mp h1l
    have h1u' : (revDigits b (k - r) m : ℝ) + radicalInverse b a < (c : ℝ) + 1 := by
      have := (div_lt_div_iff_of_pos_right hbkr_pos).mp h1u
      push_cast at this
      exact this
    have hra0 := radicalInverse_nonneg b a
    have hra1 := radicalInverse_lt_one hb a
    have hrev_eq : revDigits b (k - r) m = c := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (revDigits b (k - r) m : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hlt
        linarith
      · have : (c : ℝ) + 1 ≤ (revDigits b (k - r) m : ℝ) := by exact_mod_cast hgt
        linarith
    have hm_eq : m = m0 := by
      have := congr_arg (revDigits b (k - r)) hrev_eq
      rw [revDigits_involutive hb (k - r) m hm_lt] at this
      exact this
    apply Fin.ext
    dsimp
    omega

end OMA.P_mo_328751

theorem OMA.solution : type_of% @OMA.S_mo_328751.main :=
  ⟨OMA.P_mo_328751.part1a,
   OMA.P_mo_328751.part1b,
   OMA.P_mo_328751.part2,
   OMA.P_mo_328751.part3,
   OMA.P_mo_328751.part4,
   OMA.P_mo_328751.part5⟩
