import OMAStatements.S_oeis_a079213
namespace Proof_oeis_a079213

open Finset PowerSeries
open OMA.S_oeis_a079213

abbrev R := Polynomial ℚ
abbrev S := PowerSeries R
abbrev Point := ℕ × ℕ

def black (p : Point) : Prop := (p.1 + p.2) % 2 = 0

instance (p : Point) : Decidable (black p) := by
  unfold black
  infer_instance

def q0 (p q : Point) : Prop := p.1 < q.1 ∧ p.2 < q.2

def good (s : Finset Point) : Prop :=
  (∀ p ∈ s, black p) ∧ ∀ p ∈ s, ∀ q ∈ s, p = q ∨ q0 p q ∨ q0 q p

def grid (m n : ℕ) : Finset Point := range m ×ˢ range n

noncomputable def chains (m n : ℕ) : Finset (Finset Point) := by
  classical
  exact (grid m n).powerset.filter good

noncomputable def q1 (s : Finset Point) : R := Polynomial.X ^ s.card

noncomputable def rect (m n : ℕ) : R := ∑ s ∈ chains m n, q1 s

@[simp] theorem q2 {p : Point} {m n : ℕ} :
    p ∈ grid m n ↔ p.1 < m ∧ p.2 < n := by simp [grid]

@[simp] theorem q3 {s : Finset Point} {m n : ℕ} :
    s ∈ chains m n ↔ s ⊆ grid m n ∧ good s := by
  classical
  simp [chains]

theorem q4 {s t : Finset Point} (h : s ⊆ t) (ht : good t) : good s :=
  ⟨fun p hp => ht.1 p (h hp), fun p hp q hq => ht.2 p (h hp) q (h hq)⟩

theorem q5 {m n r t : ℕ} (hm : m ≤ r) (hn : n ≤ t) :
    chains m n ⊆ chains r t := by
  intro s hs
  obtain ⟨h, hg⟩ := q3.mp hs
  refine q3.mpr ⟨fun p hp => ?_, hg⟩
  have h' := q2.mp (h hp)
  exact q2.mpr ⟨lt_of_lt_of_le h'.1 hm, lt_of_lt_of_le h'.2 hn⟩

theorem q6 {m n : ℕ} {s : Finset Point} (h : s ∈ chains m n) :
    (m, n) ∉ s := by
  intro hs
  exact (Nat.lt_irrefl m) (q2.mp ((q3.mp h).1 hs)).1

theorem q7 {m n : ℕ} {s : Finset Point} (h : s ∈ chains m n)
    (hb : black (m, n)) : insert (m, n) s ∈ chains (m + 1) (n + 1) := by
  obtain ⟨hs, hg⟩ := q3.mp h
  have hb' : ∀ p ∈ s, q0 p (m, n) := fun _ hp => q2.mp (hs hp)
  refine q3.mpr ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · simp
    · exact (q3.mp (q5 (Nat.le_succ m) (Nat.le_succ n) h)).1 hp
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hb
    · exact hg.1 p hp
  · intro p hp q hq
    rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hb' q hq))
    · exact Or.inr (Or.inl (hb' p hp))
    · exact hg.2 p hp q hq

theorem q8 {m n : ℕ} {s : Finset Point} (h : s ∈ chains (m + 1) (n + 1))
    (hc : (m, n) ∈ s) : s.erase (m, n) ∈ chains m n := by
  obtain ⟨hs, hg⟩ := q3.mp h
  refine q3.mpr ⟨?_, q4 (erase_subset _ _) hg⟩
  intro p hp
  obtain ⟨hne, hp⟩ := mem_erase.mp hp
  have hpg := q2.mp (hs hp)
  rcases hg.2 p hp (m, n) hc with he | hl | hr
  · exact (hne he).elim
  · exact q2.mpr hl
  · exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ hpg.1) hr.1).elim

theorem q9 (m n : ℕ) :
    ((chains (m + 1) (n + 1)).filter (fun s => (m, n) ∉ s)) =
      chains m (n + 1) ∪ chains (m + 1) n := by
  ext s
  simp only [mem_filter, mem_union]
  constructor
  · rintro ⟨hs, hne⟩
    obtain ⟨hb, hg⟩ := q3.mp hs
    by_cases h : ∃ p ∈ s, p.1 = m
    · obtain ⟨p, hp, hpm⟩ := h
      right
      refine q3.mpr ⟨fun q hq => q2.mpr ⟨(q2.mp (hb hq)).1, ?_⟩, hg⟩
      have hpn := (q2.mp (hb hp)).2
      have hqn := (q2.mp (hb hq)).2
      have hqm := (q2.mp (hb hq)).1
      by_contra hn
      have hqe : q.2 = n := by omega
      rcases hg.2 p hp q hq with he | hl | hr
      · have hpc : p = (m, n) := Prod.ext hpm (by simpa [he] using hqe)
        exact hne (hpc ▸ hp)
      · exact (by have := hl.1; omega)
      · exact (by have := hr.2; omega)
    · left
      refine q3.mpr ⟨fun p hp => q2.mpr ⟨?_, (q2.mp (hb hp)).2⟩, hg⟩
      have hpm := (q2.mp (hb hp)).1
      have hne' : p.1 ≠ m := fun he => h ⟨p, hp, he⟩
      omega
  · rintro (hs | hs)
    · refine ⟨q5 (Nat.le_succ m) le_rfl hs, fun hc => ?_⟩
      exact (Nat.lt_irrefl m) (q2.mp ((q3.mp hs).1 hc)).1
    · refine ⟨q5 le_rfl (Nat.le_succ n) hs, fun hc => ?_⟩
      exact (Nat.lt_irrefl n) (q2.mp ((q3.mp hs).1 hc)).2

theorem qa (m n : ℕ) :
    chains m (n + 1) ∩ chains (m + 1) n = chains m n := by
  ext s
  simp only [mem_inter]
  constructor
  · rintro ⟨ha, hb⟩
    obtain ⟨ha, hg⟩ := q3.mp ha
    obtain ⟨hb, _⟩ := q3.mp hb
    exact q3.mpr ⟨fun p hp => q2.mpr
      ⟨(q2.mp (ha hp)).1, (q2.mp (hb hp)).2⟩, hg⟩
  · intro hs
    exact ⟨q5 le_rfl (Nat.le_succ n) hs, q5 (Nat.le_succ m) le_rfl hs⟩

theorem qb (m n : ℕ) :
    (∑ s ∈ (chains (m + 1) (n + 1)).filter (fun s => (m, n) ∈ s), q1 s) =
      if black (m, n) then Polynomial.X * rect m n else 0 := by
  classical
  split_ifs with hb
  · rw [rect, mul_sum]
    symm
    refine sum_bij (fun s _ => insert (m, n) s) ?_ ?_ ?_ ?_
    · intro s hs
      exact mem_filter.mpr ⟨q7 hs hb, mem_insert_self _ _⟩
    · intro s hs t ht he
      have h := congrArg (fun u : Finset Point => u.erase (m, n)) he
      simpa only [erase_insert (q6 hs), erase_insert (q6 ht)] using h
    · intro s hs
      obtain ⟨hs, hc⟩ := mem_filter.mp hs
      exact ⟨s.erase (m, n), q8 hs hc, insert_erase hc⟩
    · intro s hs
      simp only [q1, card_insert_of_notMem (q6 hs), pow_succ]
      exact mul_comm _ _
  · apply sum_eq_zero
    intro s hs
    obtain ⟨hs, hc⟩ := mem_filter.mp hs
    exact (hb ((q3.mp hs).2.1 _ hc)).elim

theorem qc (m n : ℕ) :
    rect (m + 1) (n + 1) - rect m (n + 1) - rect (m + 1) n + rect m n =
      if black (m, n) then Polynomial.X * rect m n else 0 := by
  classical
  have h := sum_filter_add_sum_filter_not (chains (m + 1) (n + 1)) (fun s => (m, n) ∈ s) q1
  rw [q9, qb, ← rect] at h
  have hu := sum_union_inter (s₁ := chains m (n + 1)) (s₂ := chains (m + 1) n) (f := q1)
  rw [qa, ← rect, ← rect, ← rect] at hu
  linear_combination -h + hu

@[simp] theorem qd (n : ℕ) : chains 0 n = {∅} := by
  ext s
  simp [grid]
  rintro rfl
  simp [good]

@[simp] theorem qe (n : ℕ) : chains n 0 = {∅} := by
  ext s
  simp [grid]
  rintro rfl
  simp [good]

@[simp] theorem qf (n : ℕ) : rect 0 n = 1 := by simp [rect, q1]
@[simp] theorem qg (n : ℕ) : rect n 0 = 1 := by simp [rect, q1]

theorem qh (m n : ℕ) : rect m n = rect n m := by
  classical
  let e := (Equiv.prodComm ℕ ℕ).toEmbedding
  have he (p : Point) : e p = p.swap := rfl
  have hh (s : Finset Point) (a b : ℕ) :
      s ∈ chains a b → s.map e ∈ chains b a := by
    rintro hs
    obtain ⟨hs, hg⟩ := q3.mp hs
    refine q3.mpr ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
      exact q2.mpr ⟨(q2.mp (hs hq)).2, (q2.mp (hs hq)).1⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
      simpa [black, he, Nat.add_comm] using hg.1 q hq
    · intro p hp q hq
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hp
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hq
      simpa [he, q0, and_comm, Prod.swap_inj] using hg.2 u hu v hv
  refine sum_bij (fun s _ => s.map e) (fun s hs => hh s m n hs) ?_ ?_ ?_
  · intro s _ t _ h
    exact map_inj.mp h
  · intro s hs
    refine ⟨s.map e, hh s n m hs, ?_⟩
    rw [map_map]
    have h : e.trans e = Function.Embedding.refl Point := by ext p <;> rfl
    rw [h, map_refl]
  · intro s _
    simp [q1]

noncomputable def qi (m n : ℤ) : R :=
  if 0 ≤ m ∧ 0 ≤ n then rect m.toNat n.toNat else 0

@[simp] theorem qj (m n : ℕ) : qi (m : ℤ) (n : ℤ) = rect m n := by
  simp [qi]

@[simp] theorem qk (n : ℕ) : qi 0 (n : ℤ) = 1 := by
  simpa only [Nat.cast_zero, qf] using qj 0 n

@[simp] theorem ql (n : ℕ) : qi (n : ℤ) 0 = 1 := by
  simpa only [Nat.cast_zero, qg] using qj n 0

theorem qm {m : ℤ} (h : m < 0) (n : ℤ) : qi m n = 0 := by
  simp [qi, not_le.mpr h]

theorem qn {n : ℤ} (h : n < 0) (m : ℤ) : qi m n = 0 := by
  simp [qi, not_le.mpr h]

theorem qo (m n : ℤ) : qi m n = qi n m := by
  by_cases h : 0 ≤ m ∧ 0 ≤ n
  · simp [qi, h.1, h.2, qh m.toNat n.toNat]
  · rw [qi, qi, if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]

noncomputable def qp (m n : ℤ) : R := if m = 0 ∧ n = 0 then 1 else 0

theorem qq (m n : ℤ) :
    qi m n - qi (m - 1) n - qi m (n - 1) + qi (m - 1) (n - 1) =
      qp m n + (if m % 2 = n % 2 then Polynomial.X * qi (m - 1) (n - 1) else 0) := by
  by_cases hm : 0 ≤ m
  · by_cases hn : 0 ≤ n
    · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      cases a with
      | zero =>
        cases b with
        | zero => simp [qi, qp]
        | succ b =>
          have hb : (b.succ : ℤ) ≠ 0 := by omega
          have he : (b.succ : ℤ) - 1 = b := by omega
          simp only [Nat.cast_zero, he, qk,
            qm (show (0 : ℤ) - 1 < 0 by decide), qp, hb, and_false,
            if_false, mul_zero, ite_self, add_zero, sub_zero, sub_self]
      | succ a =>
        cases b with
        | zero =>
          have ha : (a.succ : ℤ) ≠ 0 := by omega
          have he : (a.succ : ℤ) - 1 = a := by omega
          simp only [Nat.cast_zero, he, ql,
            qn (show (0 : ℤ) - 1 < 0 by decide), qp, ha, false_and,
            if_false, mul_zero, ite_self, add_zero, sub_self]
        | succ b =>
          have he₁ : (a.succ : ℤ) - 1 = a := by omega
          have he₂ : (b.succ : ℤ) - 1 = b := by omega
          have ha : (a.succ : ℤ) ≠ 0 := by omega
          have he : ((a.succ : ℤ) % 2 = (b.succ : ℤ) % 2) ↔ black (a, b) := by
            unfold black
            dsimp
            omega
          simp only [he₁, he₂, qj, qp, ha, false_and, if_false, zero_add, he]
          exact qc a b
    · have hn' : n - 1 < 0 := by omega
      simp [qn (not_le.mp hn), qn hn', qp,
        show n ≠ 0 by omega]
  · have hm' : m - 1 < 0 := by omega
    simp [qm (not_le.mp hm), qm hm', qp,
      show m ≠ 0 by omega]

theorem qr (m n : ℤ) (h : m % 2 = n % 2) :
    qi m n + qi (m - 2) (n - 2) -
        Polynomial.X * qi (m - 1) (n - 1) - Polynomial.X * qi (m - 2) (n - 2) =
      qi (m - 2) n + qi m (n - 2) + qp m n + qp (m - 1) (n - 1) := by
  have h₁ := qq m n
  have h₂ := qq (m - 1) n
  have h₃ := qq m (n - 1)
  have h₄ := qq (m - 1) (n - 1)
  have hn₂ : (m - 1) % 2 ≠ n % 2 := by omega
  have hn₃ : m % 2 ≠ (n - 1) % 2 := by omega
  have hn₄ : (m - 1) % 2 = (n - 1) % 2 := by omega
  have ho₂ : qp (m - 1) n = 0 := if_neg (by omega)
  have ho₃ : qp m (n - 1) = 0 := if_neg (by omega)
  have hs (z : ℤ) : z - 1 - 1 = z - 2 := by omega
  simp only [h, if_true] at h₁
  simp only [hn₂, if_false, ho₂, hs] at h₂
  simp only [hn₃, if_false, ho₃, hs] at h₃
  simp only [hn₄, if_true, hs] at h₄
  linear_combination h₁ + h₂ + h₃ + h₄

noncomputable def slice (d n : ℤ) : R := qi (n + 2 * d) n

noncomputable def qs (d : ℤ) : S := PowerSeries.mk fun n => slice d n

noncomputable def qt : S := 1 + X ^ 2 - y * X - y * X ^ 2

theorem qu (d : ℤ) (n k : ℕ) :
    coeff n (X ^ k * qs d) = slice d ((n : ℤ) - k) := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · simp [qs, Nat.cast_sub h]
  · exact (qn (by omega) _).symm

theorem qv (d : ℤ) (n : ℕ) :
    coeff n (if d = 0 then (1 + X : S) else 0) =
      qp ((n : ℤ) + 2 * d) n + qp ((n : ℤ) + 2 * d - 1) ((n : ℤ) - 1) := by
  have h₀ : ((n : ℤ) + 2 * d = 0 ∧ (n : ℤ) = 0) ↔ d = 0 ∧ n = 0 := by omega
  have h₁ : ((n : ℤ) + 2 * d - 1 = 0 ∧ (n : ℤ) - 1 = 0) ↔ d = 0 ∧ n = 1 := by omega
  simp only [qp, h₀, h₁]
  by_cases hd : d = 0 <;> simp [hd, coeff_one, coeff_X]

theorem qw (d : ℤ) :
    qt * qs d = qs (d - 1) + X ^ 2 * qs (d + 1) +
      (if d = 0 then 1 + X else 0) := by
  apply PowerSeries.ext
  intro n
  rw [show qt * qs d = qs d + X ^ 2 * qs d -
      C Polynomial.X * (X ^ 1 * qs d) - C Polynomial.X * (X ^ 2 * qs d) by
        unfold qt y
        ring]
  simp only [map_add, map_sub, coeff_C_mul, qu, qv]
  simp only [qs, coeff_mk, slice, Nat.cast_ofNat]
  have h := qr ((n : ℤ) + 2 * d) n (by omega)
  have e₁ : (n : ℤ) + 2 * d - 1 = (n : ℤ) - 1 + 2 * d := by omega
  have e₂ : (n : ℤ) + 2 * d - 2 = (n : ℤ) - 2 + 2 * d := by omega
  have e₃ : (n : ℤ) + 2 * d - 2 = (n : ℤ) + 2 * (d - 1) := by omega
  have e₄ : (n : ℤ) + 2 * d = (n : ℤ) - 2 + 2 * (d + 1) := by omega
  convert h using 1
  · simp only [Nat.cast_one, e₁, e₂]
  · simp only [e₃, ← e₄, add_assoc]

theorem qx : qs (-1) = X ^ 2 * qs 1 := by
  apply PowerSeries.ext
  intro n
  rw [qu]
  simp only [qs, coeff_mk, slice, Nat.cast_ofNat]
  change qi ((n : ℤ) + 2 * (-1)) n = qi ((n : ℤ) - 2 + 2 * 1) ((n : ℤ) - 2)
  rw [qo]
  congr 1
  omega

theorem qy :
    qt * qs 0 = 1 + X + 2 * X ^ 2 * qs 1 := by
  have h := qw 0
  rw [show (0 : ℤ) - 1 = -1 by decide, show (0 : ℤ) + 1 = 1 by decide,
    qx, if_pos rfl] at h
  linear_combination h

noncomputable def qz (d : ℤ) : S :=
  qs d * qs (d + 2) - qs (d + 1) ^ 2

theorem qA (d : ℤ) (hd : 0 ≤ d) :
    qz d = X ^ 2 * qz (d + 1) := by
  have h₁ := qw (d + 1)
  have h₂ := qw (d + 2)
  rw [if_neg (by omega : d + 1 ≠ 0), add_zero,
    show d + 1 - 1 = d by omega, show d + 1 + 1 = d + 2 by omega] at h₁
  rw [if_neg (by omega : d + 2 ≠ 0), add_zero,
    show d + 2 - 1 = d + 1 by omega, show d + 2 + 1 = d + 3 by omega] at h₂
  unfold qz
  rw [show d + 1 + 2 = d + 3 by omega, show d + 1 + 1 = d + 2 by omega]
  linear_combination -qs (d + 2) * h₁ + qs (d + 1) * h₂

theorem qB (d : ℤ) (hd : 0 ≤ d) : qz d = 0 := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    rw [qA d hd, coeff_X_pow_mul', map_zero]
    split_ifs with h
    · exact (ih (n - 2) (by omega) (d + 1) (by omega)).trans (map_zero _)
    · rfl

theorem qC :
    (qs 0) ^ 2 * (qt ^ 2 - 4 * X ^ 2) = (1 + X) ^ 2 := by
  have h₁ := qw 1
  norm_num at h₁
  have hd := qB 0 (by decide)
  unfold qz at hd
  norm_num at hd
  have h : qt * qs 0 * qs 1 =
      qs 0 ^ 2 + X ^ 2 * qs 1 ^ 2 := by
    linear_combination qs 0 * h₁ + X ^ 2 * hd
  have hm : qt * qs 0 - 2 * X ^ 2 * qs 1 = 1 + X := by
    linear_combination qy
  rw [← hm]
  linear_combination 4 * X ^ 2 * h

def qD (n : ℕ) : (Fin n × Fin n) ↪ Point :=
  Function.Embedding.prodMap Fin.valEmbedding Fin.valEmbedding

theorem qE {n : ℕ} (s : Finset (Fin n × Fin n)) :
    good (s.map (qD n)) ↔
      (∀ p ∈ s, (p.1.val + p.2.val) % 2 = 0) ∧
        ∀ p ∈ s, ∀ q ∈ s, p = q ∨ (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2) := by
  simp only [good, forall_mem_map, black, q0, Function.Embedding.apply_eq_iff_eq]
  rfl

theorem qF (n k : ℕ) :
    T n k = ((chains n n).filter (fun s => s.card = k)).card := by
  classical
  unfold T
  let e := qD n
  refine card_bij (fun s _ => s.map e) ?_ ?_ ?_
  · intro s hs
    obtain ⟨hs, hg⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨q3.mpr ⟨?_, (qE s).mpr hg⟩, ?_⟩
    · intro p hp
      obtain ⟨q, _, rfl⟩ := mem_map.mp hp
      exact q2.mpr ⟨q.1.isLt, q.2.isLt⟩
    · rw [card_map]
      exact (mem_powersetCard.mp hs).2
  · intro s _ t _ h
    exact map_inj.mp h
  · intro s hs
    obtain ⟨hs, hk⟩ := mem_filter.mp hs
    obtain ⟨hs, hg⟩ := q3.mp hs
    let t := s.preimage e e.injective.injOn
    have hmap : t.map e = s := by
      ext p
      constructor
      · intro h
        obtain ⟨q, hq, rfl⟩ := mem_map.mp h
        exact mem_preimage.mp hq
      · intro h
        obtain ⟨h₁, h₂⟩ := q2.mp (hs h)
        let q : Fin n × Fin n := (⟨p.1, h₁⟩, ⟨p.2, h₂⟩)
        exact mem_map.mpr ⟨q, mem_preimage.mpr h, rfl⟩
    refine ⟨t, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩, hmap⟩
    · rw [← card_map e, hmap, hk]
    · apply (qE t).mp
      change good (t.map e)
      rwa [hmap]

theorem qG {m n : ℕ} {s : Finset Point} (hs : s ∈ chains m n) : s.card ≤ m := by
  obtain ⟨hs, hg⟩ := q3.mp hs
  have h := card_le_card_of_injOn (s := s) (t := range m) Prod.fst
    (fun _ hp => mem_range.mpr (q2.mp (hs hp)).1) (by
      intro p hp q hq he
      rcases hg.2 p hp q hq with heq | hl | hr
      · exact heq
      · exact (Nat.ne_of_lt hl.1 he).elim
      · exact (Nat.ne_of_lt hr.1 he.symm).elim)
  simpa using h

theorem qH : qs 0 = G := by
  classical
  apply PowerSeries.ext
  intro n
  simp only [qs, G, coeff_mk, slice, mul_zero, add_zero, qj]
  unfold rect
  have hsize : ∀ s ∈ chains n n, s.card ∈ range (n + 1) :=
    fun _ hs => mem_range.mpr (Nat.lt_succ_of_le (qG hs))
  rw [← sum_fiberwise_of_maps_to hsize q1]
  apply sum_congr rfl
  intro k _
  rw [qF]
  calc
    (∑ s ∈ (chains n n).filter (fun s => s.card = k), q1 s) =
        ∑ _s ∈ (chains n n).filter (fun s => s.card = k), (Polynomial.X : R)^k := by
      apply sum_congr rfl
      intro s hs
      rw [q1, (mem_filter.mp hs).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem qI :
    G ^ 2 * ((1 + X - X * y) * ((1 - X) ^ 2 - X * y * (1 + X))) = 1 + X := by
  have h := qC
  rw [qH] at h
  have hfac : qt ^ 2 - 4 * X ^ 2 =
      (1 + X) * ((1 + X - X * y) * ((1 - X) ^ 2 - X * y * (1 + X))) := by
    unfold qt
    ring
  rw [hfac] at h
  have hunit : IsUnit (1 + X : S) := isUnit_iff_constantCoeff.mpr (by simp)
  apply hunit.mul_left_cancel
  rw [← mul_left_comm, h, pow_two]

end Proof_oeis_a079213

theorem OMA.solution : type_of% @OMA.S_oeis_a079213.main := by
  exact Proof_oeis_a079213.qI
