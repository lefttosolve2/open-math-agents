import OMAStatements.S_oeis_a008278

open scoped BigOperators

namespace OMA.S_oeis_a008278

private abbrev q0 (n : ℕ) := ∀ i : Fin n, Fin (i.val + 1)

private def q1 {n : ℕ} (f : q0 n) (i : Fin n) : ℕ := (f i).val

private def q2 {n : ℕ} (f : q0 n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => q1 f i ≠ 0)

private theorem q3 {n : ℕ} (f : q0 n) (i : Fin n) :
    i ∈ q2 f ↔ q1 f i ≠ 0 := by
  simp [q2]

private def distinct {n : ℕ} (f : q0 n) : Prop :=
  Set.InjOn (q1 f) (q2 f : Set (Fin n))

private theorem q4 {n : ℕ} {f : q0 n} :
    distinct f ↔
      ∀ i j : Fin n, q1 f i ≠ 0 → q1 f j ≠ 0 →
        q1 f i = q1 f j → i = j := by
  constructor
  · intro h i j hi hj he
    exact h ((q3 f i).2 hi) ((q3 f j).2 hj) he
  · intro h i hi j hj he
    exact h i j ((q3 f i).1 hi) ((q3 f j).1 hj) he

private def q5 (n t : ℕ) :=
  {f : q0 n // (q2 f).card = t ∧ distinct f}

private noncomputable instance (n t : ℕ) : Fintype (q5 n t) := by
  classical
  unfold q5
  infer_instance

private def q6 {n : ℕ} (f : q0 n) (a : Fin (n + 1)) : q0 (n + 1) :=
  @Fin.snoc n (fun i => Fin (i.val + 1)) f a

private theorem q7 {n : ℕ} (f : q0 n) (a : Fin (n + 1)) (i : Fin n) :
    q1 (q6 f a) i.castSucc = q1 f i := by
  simp only [q1, q6, Fin.snoc_castSucc]

private theorem q8 {n : ℕ} (f : q0 n) (a : Fin (n + 1)) :
    q1 (q6 f a) (Fin.last n) = a.val := by
  simp only [q1, q6, Fin.snoc_last]

private theorem q9 {n : ℕ} {f g : q0 n} {a b : Fin (n + 1)} :
    q6 f a = q6 g b ↔ f = g ∧ a = b := by
  unfold q6
  exact Fin.snoc_inj

private theorem qa {n : ℕ} (s : Finset (Fin n)) :
    Fin.last n ∉ s.map Fin.castSuccEmb := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
  exact Fin.castSucc_ne_last i hi

private theorem qb {n : ℕ} (f : q0 n) (a : Fin (n + 1)) :
    (q2 (q6 f a)).card = (q2 f).card + if a.val = 0 then 0 else 1 := by
  classical
  let old := (q2 f).map Fin.castSuccEmb
  have hn : Fin.last n ∉ old := qa _
  have hactive : q2 (q6 f a) = if a.val = 0 then old else insert (Fin.last n) old := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · by_cases h : a.val = 0 <;> simp [h, q3, q8, hn]
    · have hm : j.castSucc ∈ old ↔ j ∈ q2 f := Finset.mem_map' Fin.castSuccEmb
      by_cases h : a.val = 0
      · simp only [h, if_true, hm, q3, q7]
      · simp only [h, if_false, Finset.mem_insert, Fin.castSucc_ne_last j, false_or, hm,
          q3, q7]
  have hold : old.card = (q2 f).card := Finset.card_map _
  by_cases h : a.val = 0
  · rw [hactive, if_pos h, if_pos h, hold, Nat.add_zero]
  · rw [hactive, if_neg h, if_neg h, Finset.card_insert_of_notMem hn, hold]

private def used {n : ℕ} (f : q0 n) : Finset ℕ :=
  (q2 f).image (q1 f)

private theorem qc {n : ℕ} (f : q0 n) (v : ℕ) :
    v ∈ used f ↔ ∃ i : Fin n, q1 f i ≠ 0 ∧ q1 f i = v := by
  simp only [used, Finset.mem_image, q3]

private theorem qd {n : ℕ} (f : q0 n) (a : Fin (n + 1)) :
    distinct (q6 f a) ↔ distinct f ∧ (a.val ≠ 0 → a.val ∉ used f) := by
  simp only [q4]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i j hi hj he
      have hij : i.castSucc = j.castSucc := by
        apply h
        · simpa only [q7] using hi
        · simpa only [q7] using hj
        · simpa only [q7] using he
      exact Fin.castSucc_injective n hij
    · intro ha hu
      obtain ⟨i, hi, he⟩ := (qc f a.val).1 hu
      apply Fin.castSucc_ne_last i
      apply h
      · simpa only [q7] using hi
      · simpa only [q8] using ha
      · simpa only [q7, q8] using he
  · rintro ⟨hf, ha⟩ i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · intro _ _ _
        rfl
      · simp only [q8, q7]
        intro hnew hold he
        exact (ha hnew ((qc f a.val).2 ⟨j, hold, he.symm⟩)).elim
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [q8, q7]
        intro hold hnew he
        exact (ha hnew ((qc f a.val).2 ⟨i, hold, he⟩)).elim
      · simp only [q7]
        intro hi hj he
        exact congrArg Fin.castSucc (hf i j hi hj he)

private def qe {n : ℕ} (f : q0 n) : Finset ℕ :=
  Finset.Icc 1 n \ used f

private theorem qf {n : ℕ} (f : q0 n) (v : ℕ) :
    v ∈ qe f ↔ (1 ≤ v ∧ v ≤ n) ∧ v ∉ used f := by
  simp only [qe, Finset.mem_sdiff, Finset.mem_Icc]

private theorem qg {n t : ℕ} (f : q5 n t) :
    (qe f.1).card = n - t := by
  have hsub : used f.1 ⊆ Finset.Icc 1 n := by
    intro v hv
    obtain ⟨i, hi, he⟩ := (qc f.1 v).1 hv
    have hb : q1 f.1 i < i.val + 1 := (f.1 i).isLt
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hu : (used f.1).card = t :=
    (Finset.card_image_of_injOn f.2.2).trans f.2.1
  unfold qe
  rw [Finset.card_sdiff_of_subset hsub, hu, Nat.card_Icc]
  simp

private def qh {n : ℕ} {f : q0 n} (a : ↥(qe f)) : Fin (n + 1) :=
  ⟨a.val, Nat.lt_succ_of_le ((qf f a.val).1 a.property).1.2⟩

private theorem qi {n : ℕ} {f : q0 n} (a : ↥(qe f)) :
    (qh a).val ≠ 0 :=
  Nat.ne_of_gt ((qf f a.val).1 a.property).1.1

private def qj {n t : ℕ} (f : q5 n (t + 1)) : q5 (n + 1) (t + 1) :=
  ⟨q6 f.1 0, by
    constructor
    · rw [qb, if_pos (show (0 : Fin (n + 1)).val = 0 from rfl), Nat.add_zero]
      exact f.2.1
    · exact (qd _ _).2 ⟨f.2.2, fun h => (h rfl).elim⟩⟩

private def qk {n t : ℕ} (f : q5 n t) (a : ↥(qe f.1)) :
    q5 (n + 1) (t + 1) :=
  ⟨q6 f.1 (qh a), by
    constructor
    · rw [qb, if_neg (qi a), f.2.1]
    · exact (qd _ _).2 ⟨f.2.2, fun _ => ((qf f.1 a.val).1 a.2).2⟩⟩

private noncomputable def ql (n t : ℕ) :
    (q5 n (t + 1) ⊕ (Σ f : q5 n t, ↥(qe f.1))) ≃ q5 (n + 1) (t + 1) := by
  classical
  let extend : (q5 n (t + 1) ⊕ (Σ f : q5 n t, ↥(qe f.1))) →
      q5 (n + 1) (t + 1) :=
    Sum.elim qj (fun s => qk s.1 s.2)
  refine Equiv.ofBijective extend ⟨?_, ?_⟩
  · intro x y h
    rcases x with f | ⟨f, a⟩ <;> rcases y with g | ⟨g, b⟩
    · have he : q6 f.1 0 = q6 g.1 0 := congrArg Subtype.val h
      exact congrArg Sum.inl (Subtype.ext (q9.mp he).1)
    · have he : q6 f.1 0 = q6 g.1 (qh b) := congrArg Subtype.val h
      have hz := congrArg Fin.val (q9.mp he).2
      exact (qi b hz.symm).elim
    · have he : q6 f.1 (qh a) = q6 g.1 0 := congrArg Subtype.val h
      have hz := congrArg Fin.val (q9.mp he).2
      exact (qi a hz).elim
    · have he : q6 f.1 (qh a) = q6 g.1 (qh b) :=
        congrArg Subtype.val h
      have hf : f = g := Subtype.ext (q9.mp he).1
      subst g
      have hab : a = b := Subtype.ext (congrArg Fin.val (q9.mp he).2)
      subst b
      rfl
  · intro g
    let f : q0 n := fun i => g.1 i.castSucc
    let a : Fin (n + 1) := g.1 (Fin.last n)
    have he : q6 f a = g.1 := Fin.snoc_init_self g.1
    have hc : distinct (q6 f a) := by
      rw [he]
      exact g.2.2
    have hd := (qd f a).1 hc
    have hcard : (q2 (q6 f a)).card = t + 1 := by
      rw [he]
      exact g.2.1
    rw [qb] at hcard
    by_cases ha : a.val = 0
    · rw [if_pos ha, Nat.add_zero] at hcard
      let g₀ : q5 n (t + 1) := ⟨f, hcard, hd.1⟩
      have hz : (0 : Fin (n + 1)) = a := Fin.ext ha.symm
      refine ⟨Sum.inl g₀, Subtype.ext ?_⟩
      change q6 f 0 = g.1
      rw [hz, he]
    · rw [if_neg ha] at hcard
      let g₀ : q5 n t := ⟨f, by omega, hd.1⟩
      have hbound : a.val ≤ n := Nat.le_of_lt_succ a.isLt
      let b : ↥(qe g₀.1) :=
        ⟨a.val, (qf f a.val).2 ⟨⟨Nat.pos_of_ne_zero ha, hbound⟩, hd.2 ha⟩⟩
      have hb : qh b = a := Fin.ext rfl
      refine ⟨Sum.inr ⟨g₀, b⟩, Subtype.ext ?_⟩
      change q6 f (qh b) = g.1
      rw [hb, he]

private theorem qm (n t : ℕ) :
    Fintype.card (q5 (n + 1) (t + 1)) =
      Fintype.card (q5 n (t + 1)) + (n - t) * Fintype.card (q5 n t) := by
  classical
  rw [Fintype.card_congr (ql n t).symm, Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_coe, qg, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]

private theorem qn (n : ℕ) : Fintype.card (q5 n 0) = 1 := by
  classical
  let f : q0 n := fun _ => 0
  have hf (i : Fin n) : q1 f i = 0 := rfl
  have hactive : q2 f = ∅ := by
    ext i
    simp [q3, hf]
  let inhabitant : q5 n 0 :=
    ⟨f, by simp [hactive], q4.mpr (fun i _ hi _ _ => (hi (hf i)).elim)⟩
  let : Unique (q5 n 0) := {
    default := inhabitant
    uniq := fun g => Subtype.ext (by
      funext i
      have he : q2 g.1 = ∅ := Finset.card_eq_zero.mp g.2.1
      apply Fin.ext
      change q1 g.1 i = q1 f i
      rw [hf]
      by_contra hn
      have hm := (q3 g.1 i).2 hn
      rw [he] at hm
      exact Finset.notMem_empty i hm)
  }
  exact Fintype.card_unique

private theorem qo {n t : ℕ} (h : n < t) : Fintype.card (q5 n t) = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun f => ?_⟩
  have hb : (q2 f.1).card ≤ n := by
    simpa using (Finset.card_le_card (Finset.subset_univ (q2 f.1)))
  exact (not_le_of_gt h) (f.2.1 ▸ hb)

private theorem qp (n k : ℕ) : stirling2 n k = Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [stirling2, Nat.stirlingSecond_succ_succ, ih]

private theorem qq (n t : ℕ) (ht : t ≤ n) :
    Fintype.card (q5 n t) = stirling2 n (n - t) := by
  induction n generalizing t with
  | zero =>
    have hz : t = 0 := by omega
    subst t
    rw [qn]
    rfl
  | succ n ih =>
    cases t with
    | zero =>
      rw [qn, Nat.sub_zero, qp, Nat.stirlingSecond_self]
    | succ t =>
      rw [qm]
      by_cases h : t < n
      · have he : n + 1 - (t + 1) = (n - (t + 1)) + 1 := by omega
        have hm : n - t = (n - (t + 1)) + 1 := by omega
        rw [ih (t + 1) (by omega), ih t (by omega), he, stirling2, ← hm, Nat.add_comm]
      · have ht' : t = n := by omega
        subst t
        rw [qo (Nat.lt_succ_self n), Nat.sub_self, Nat.zero_mul, Nat.add_zero,
          Nat.sub_self]
        rfl

private noncomputable def qr {m : ℕ} (i : Fin (m + 1)) : ℕ :=
  Nat.nth Nat.Prime (m - i.val)

private theorem qs {m : ℕ} (i : Fin (m + 1)) : Nat.Prime (qr i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private theorem qt {m : ℕ} :
    Function.Injective (qr : Fin (m + 1) → ℕ) := by
  intro i j h
  have hr : m - i.val = m - j.val :=
    Nat.nth_injective Nat.infinite_setOfPred_prime h
  have hi := i.isLt
  have hj := j.isLt
  exact Fin.ext (by omega)

private noncomputable def qu (m : ℕ) (e : Fin (m + 1) → ℕ) : ℕ :=
  ∏ i, qr i ^ e i

private theorem qv (m : ℕ) (e : Fin (m + 1) → ℕ) :
    qu m e ≠ 0 := by
  unfold qu
  exact Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (qs i).ne_zero)

private theorem qw (m : ℕ) :
    superprimorial m = qu m Fin.val := by
  classical
  unfold superprimorial qu
  have hinterval : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hmnot : m + 1 ∉ Finset.Icc 1 m := by
    intro h
    have hh := (Finset.mem_Icc.mp h).2
    omega
  calc
    (∏ i ∈ Finset.Icc 1 m, Nat.nth Nat.Prime (i - 1) ^ (m + 1 - i)) =
        ∏ i ∈ Finset.Icc 1 (m + 1), Nat.nth Nat.Prime (i - 1) ^ (m + 1 - i) := by
          rw [hinterval, Finset.prod_insert hmnot, Nat.sub_self, pow_zero, one_mul]
    _ = ∏ i : Fin (m + 1), qr i ^ i.val := by
      refine Finset.prod_bij
        (fun i hi => (⟨m + 1 - i, by
          have hl := (Finset.mem_Icc.mp hi).1
          omega⟩ : Fin (m + 1))) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_univ _
      · intro i hi j hj h
        have hi' := Finset.mem_Icc.mp hi
        have hj' := Finset.mem_Icc.mp hj
        have hv := congrArg Fin.val h
        change m + 1 - i = m + 1 - j at hv
        omega
      · intro j _
        have hj := j.isLt
        refine ⟨m + 1 - j.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        apply Fin.ext
        change m + 1 - (m + 1 - j.val) = j.val
        omega
      · intro i hi
        have hi' := Finset.mem_Icc.mp hi
        have he : m - (m + 1 - i) = i - 1 := by omega
        change Nat.nth Nat.Prime (i - 1) ^ (m + 1 - i) =
          Nat.nth Nat.Prime (m - (m + 1 - i)) ^ (m + 1 - i)
        rw [he]

private theorem qx (m : ℕ) (e : Fin (m + 1) → ℕ) (p : ℕ) :
    (qu m e).factorization p =
      ∑ i : Fin (m + 1), if p = qr i then e i else 0 := by
  unfold qu
  rw [Nat.factorization_prod_apply (fun i _ => pow_ne_zero (e i) (qs i).ne_zero)]
  apply Finset.sum_congr rfl
  intro i _
  rw [(qs i).factorization_pow]
  by_cases hp : p = qr i
  · rw [hp, if_pos rfl, Finsupp.single_eq_same]
  · rw [if_neg hp, Finsupp.single_eq_of_ne hp]

private theorem qy {m : ℕ} (e : Fin (m + 1) → ℕ) (i : Fin (m + 1)) :
    (qu m e).factorization (qr i) = e i := by
  rw [qx, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [if_pos rfl]
  · intro j _ hji
    exact if_neg (fun he => hji (qt he.symm))

private theorem qz {m : ℕ} (e : Fin (m + 1) → ℕ) (p : ℕ)
    (hp : ∀ i : Fin (m + 1), p ≠ qr i) :
    (qu m e).factorization p = 0 := by
  simp only [qx, hp, if_false, Finset.sum_const_zero]

private theorem qA {m t d : ℕ} {f : q0 (m + 1)}
    (hat : ∀ i, d.factorization (qr i) = q1 f i)
    (hout : ∀ p, (∀ i : Fin (m + 1), p ≠ qr i) → d.factorization p = 0) :
    Good t d ↔ (q2 f).card = t ∧ distinct f := by
  classical
  have hmem (p : ℕ) : p ∈ d.primeFactors ↔ d.factorization p ≠ 0 := by
    simpa only [Nat.support_factorization] using
      (Finsupp.mem_support_iff (f := d.factorization) (a := p))
  have hmemAt (i : Fin (m + 1)) : qr i ∈ d.primeFactors ↔ q1 f i ≠ 0 := by
    rw [hmem, hat]
  have himage : d.primeFactors = (q2 f).image qr := by
    ext p
    rw [Finset.mem_image]
    constructor
    · intro hp
      have hex : ∃ i : Fin (m + 1), qr i = p := by
        by_contra h
        exact (hmem p).1 hp (hout p (fun i he => h ⟨i, he.symm⟩))
      obtain ⟨i, rfl⟩ := hex
      exact ⟨i, (q3 f i).2 ((hmemAt i).1 hp), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact (hmemAt i).2 ((q3 f i).1 hi)
  have hc : d.primeFactors.card = (q2 f).card := by
    rw [himage, Finset.card_image_of_injective _ qt]
  unfold Good
  rw [hc, q4]
  constructor
  · rintro ⟨hcard, hd⟩
    refine ⟨hcard, ?_⟩
    intro i j hi hj he
    apply qt
    apply hd ((hmemAt i).2 hi) ((hmemAt j).2 hj)
    rw [hat, hat, he]
  · rintro ⟨hcard, hf⟩
    refine ⟨hcard, ?_⟩
    intro p hp q hq he
    change p ∈ d.primeFactors at hp
    change q ∈ d.primeFactors at hq
    rw [himage, Finset.mem_image] at hp hq
    obtain ⟨i, hi, rfl⟩ := hp
    obtain ⟨j, hj, rfl⟩ := hq
    rw [hat, hat] at he
    exact congrArg qr (hf i j ((q3 f i).1 hi) ((q3 f j).1 hj) he)

private def qB (m t : ℕ) := {d : ℕ // d ∣ superprimorial m ∧ Good t d}

private noncomputable def qC {m t : ℕ} (f : q5 (m + 1) t) :
    qB m t := by
  let d := qu m (q1 f.1)
  have hd : d ≠ 0 := qv _ _
  have hs : superprimorial m ≠ 0 := by
    rw [qw]
    exact qv _ _
  refine ⟨d, (Nat.factorization_le_iff_dvd hd hs).1 ?_, ?_⟩
  · intro p
    rw [qw]
    by_cases hp : ∃ i : Fin (m + 1), p = qr i
    · obtain ⟨i, rfl⟩ := hp
      change (qu m (q1 f.1)).factorization (qr i) ≤
        (qu m Fin.val).factorization (qr i)
      rw [qy, qy]
      exact Nat.le_of_lt_succ (f.1 i).isLt
    · have hout (i : Fin (m + 1)) : p ≠ qr i := fun he => hp ⟨i, he⟩
      change (qu m (q1 f.1)).factorization p ≤ _
      rw [qz _ _ hout]
      exact Nat.zero_le _
  · exact (qA (qy (q1 f.1))
      (qz (q1 f.1))).2 f.2

private noncomputable def qD (m t : ℕ) : q5 (m + 1) t ≃ qB m t := by
  classical
  refine Equiv.ofBijective qC ⟨?_, ?_⟩
  · intro f g h
    apply Subtype.ext
    funext i
    apply Fin.ext
    have he := congrArg (fun d : qB m t => d.1.factorization (qr i)) h
    change (qu m (q1 f.1)).factorization (qr i) =
      (qu m (q1 g.1)).factorization (qr i) at he
    rw [qy, qy] at he
    exact he
  · intro d
    have hs : superprimorial m ≠ 0 := by
      rw [qw]
      exact qv _ _
    have hd : d.1 ≠ 0 := ne_zero_of_dvd_ne_zero hs d.2.1
    have hle := (Nat.factorization_le_iff_dvd hd hs).2 d.2.1
    have hbound (i : Fin (m + 1)) : d.1.factorization (qr i) ≤ i.val := by
      calc
        d.1.factorization (qr i) ≤ (superprimorial m).factorization (qr i) :=
          hle (qr i)
        _ = i.val := by rw [qw, qy]
    let f : q0 (m + 1) :=
      fun i => ⟨d.1.factorization (qr i), Nat.lt_succ_of_le (hbound i)⟩
    have hat (i : Fin (m + 1)) : d.1.factorization (qr i) = q1 f i := rfl
    have hout (p : ℕ) (hp : ∀ i : Fin (m + 1), p ≠ qr i) :
        d.1.factorization p = 0 := by
      apply Nat.eq_zero_of_le_zero
      calc
        d.1.factorization p ≤ (superprimorial m).factorization p := hle p
        _ = 0 := by rw [qw, qz _ _ hp]
    let g : q5 (m + 1) t := ⟨f, (qA hat hout).1 d.2.2⟩
    refine ⟨g, Subtype.ext ?_⟩
    change qu m (q1 f) = d.1
    apply Nat.eq_of_factorization_eq (qv _ _) hd
    intro p
    by_cases hp : ∃ i : Fin (m + 1), p = qr i
    · obtain ⟨i, rfl⟩ := hp
      rw [qy, hat i]
    · have hp' (i : Fin (m + 1)) : p ≠ qr i := fun he => hp ⟨i, he⟩
      rw [qz _ _ hp', hout p hp']

end OMA.S_oeis_a008278

open OMA.S_oeis_a008278

theorem OMA.solution : type_of% @OMA.S_oeis_a008278.main := by
  intro n k hk hkn
  cases n with
  | zero => omega
  | succ m =>
    change Nat.card (qB m (k - 1)) = stirling2 (m + 1) (m + 1 - k + 1)
    have he : m + 1 - (k - 1) = m + 1 - k + 1 := by omega
    rw [← Nat.card_congr (qD m (k - 1)), Nat.card_eq_fintype_card,
      qq _ _ (by omega), he]
