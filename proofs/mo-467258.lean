import OMAStatements.S_mo_467258

/-!
# Refutation of the Non-Cancelling Intersections Conjecture (mo-467258)

Following Hermann Wilhelm (arXiv:2608.27416) and the zeta-basis simplification
noted there, we construct for a prime p >= 10^8 a finite antichain S indexed by
the points of F_p^2 whose non-cancelling intersections cannot build the full
union via disjoint unions and subset complements.
-/

namespace OMA.P467258

open Finset OMA.S_mo_467258

/-! ### Part 1: Affine plane F_p^2 and incidence identities -/

abbrev Pt (p : ℕ) := ZMod p × ZMod p
abbrev Line (p : ℕ) := (ZMod p × ZMod p) ⊕ ZMod p

def onLine (p : ℕ) (x : Pt p) : Line p → Prop
  | Sum.inl (m, b) => x.2 = m * x.1 + b
  | Sum.inr c => x.1 = c

instance (p : ℕ) (x : Pt p) (ℓ : Line p) : Decidable (onLine p x ℓ) := by
  cases ℓ with
  | inl mb => exact inferInstanceAs (Decidable (x.2 = mb.1 * x.1 + mb.2))
  | inr c => exact inferInstanceAs (Decidable (x.1 = c))

def linePts (p : ℕ) [NeZero p] (ℓ : Line p) : Finset (Pt p) :=
  Finset.univ.filter (fun x => onLine p x ℓ)

lemma card_linePts {p : ℕ} [NeZero p] (ℓ : Line p) : (linePts p ℓ).card = p := by
  cases ℓ with
  | inl mb =>
    have hbij : linePts p (Sum.inl mb) =
        Finset.univ.image (fun t : ZMod p => (t, mb.1 * t + mb.2)) := by
      ext ⟨x, y⟩
      change (x, y) ∈ Finset.univ.filter (fun q => onLine p q (Sum.inl mb)) ↔ _
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [mem_univ, true_and, onLine]
      constructor
      · intro h; exact ⟨x, Prod.ext rfl h.symm⟩
      · rintro ⟨t, ht⟩; exact (Prod.mk.inj ht).2.symm.trans (by rw [(Prod.mk.inj ht).1])
    rw [hbij, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), card_univ, ZMod.card]
  | inr c =>
    have hbij : linePts p (Sum.inr c) = Finset.univ.image (fun t : ZMod p => (c, t)) := by
      ext ⟨x, y⟩
      change (x, y) ∈ Finset.univ.filter (fun q => onLine p q (Sum.inr c)) ↔ _
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [mem_univ, true_and, onLine]
      constructor
      · intro h; exact ⟨y, Prod.ext h.symm rfl⟩
      · rintro ⟨t, ht⟩; exact (Prod.mk.inj ht).1.symm
    rw [hbij, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), card_univ, ZMod.card]

lemma card_lines_through {p : ℕ} [NeZero p] (x : Pt p) :
    (Finset.univ.filter (fun ℓ : Line p => onLine p x ℓ)).card = p + 1 := by
  let S : Finset (Line p) :=
    insert (Sum.inr x.1) (Finset.univ.image (fun m : ZMod p => Sum.inl (m, x.2 - m * x.1)))
  have hEq : Finset.univ.filter (fun ℓ : Line p => onLine p x ℓ) = S := by
    ext ℓ
    simp only [S, mem_filter, mem_univ, true_and, mem_insert, mem_image]
    cases ℓ with
    | inl mb =>
      simp only [onLine, reduceCtorEq, false_or, Sum.inl.injEq]
      constructor
      · intro h; exact ⟨mb.1, Prod.ext rfl (by rw [h]; ring)⟩
      · rintro ⟨m, hm⟩
        have h1 : m = mb.1 := (Prod.mk.inj hm).1
        have h2 : x.2 - m * x.1 = mb.2 := (Prod.mk.inj hm).2
        rw [← h2, h1]; ring
    | inr c =>
      simp only [onLine, Sum.inr.injEq, reduceCtorEq, exists_false, or_false]
      exact eq_comm
  rw [hEq, card_insert_of_notMem]
  · rw [card_image_of_injective _ (fun a b h => (Prod.mk.inj (Sum.inl.inj h)).1),
      card_univ, ZMod.card]
  · simp

lemma existsUnique_line {p : ℕ} [Fact p.Prime] {x y : Pt p} (hxy : x ≠ y) :
    ∃! ℓ : Line p, onLine p x ℓ ∧ onLine p y ℓ := by
  by_cases hx : x.1 = y.1
  · refine ⟨Sum.inr x.1, ⟨rfl, hx.symm⟩, ?_⟩
    rintro (⟨m, b⟩ | c) ⟨h1, h2⟩
    · simp only [onLine] at h1 h2
      have hy : x.2 = y.2 := by rw [h1, h2, hx]
      exact (hxy (Prod.ext hx hy)).elim
    · simp only [onLine] at h1; rw [h1]
  · have hsub : y.1 - x.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    let m : ZMod p := (y.2 - x.2) / (y.1 - x.1)
    let b : ZMod p := x.2 - m * x.1
    refine ⟨Sum.inl (m, b), ⟨?_, ?_⟩, ?_⟩
    · simp only [onLine, b]; ring
    · simp only [onLine, b, m]
      have hmul : (y.2 - x.2) / (y.1 - x.1) * (y.1 - x.1) = y.2 - x.2 :=
        div_mul_cancel₀ _ hsub
      linear_combination -hmul
    · rintro (⟨m', b'⟩ | c) ⟨h1, h2⟩
      · simp only [onLine] at h1 h2
        have hm' : m' * (y.1 - x.1) = y.2 - x.2 := by linear_combination h1 - h2
        have hm : m' = m := by
          dsimp only [m]
          exact eq_div_of_mul_eq hsub hm'
        have hb : b' = b := by dsimp only [b]; rw [← hm]; linear_combination -h1
        rw [hm, hb]
      · simp only [onLine] at h1 h2
        exact (hx (h1.trans h2.symm)).elim

lemma card_line_type (p : ℕ) [NeZero p] : Fintype.card (Line p) = p * p + p := by
  simp [Line, ZMod.card]

lemma sum_trace_card {p : ℕ} [NeZero p] (T : Finset (Pt p)) :
    ∑ ℓ : Line p, (T ∩ linePts p ℓ).card = T.card * (p + 1) := by
  have h1 : ∀ ℓ : Line p,
      (T ∩ linePts p ℓ).card = ∑ x ∈ T, if onLine p x ℓ then 1 else 0 := by
    intro ℓ
    rw [← card_filter]
    congr 1
    ext x
    simp [linePts]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x ∈ T, (∑ ℓ : Line p, if onLine p x ℓ then 1 else 0) = p + 1 := by
    intro x _
    rw [← card_filter]
    exact card_lines_through x
  rw [sum_congr rfl h2, sum_const, smul_eq_mul]

lemma card_offDiag_eq_mul_pred {α : Type*} [DecidableEq α] (s : Finset α) :
    s.offDiag.card = s.card * (s.card - 1) := by
  rw [Finset.offDiag_card, Nat.mul_sub_one]

lemma sum_trace_mul_pred {p : ℕ} [Fact p.Prime] (T : Finset (Pt p)) :
    ∑ ℓ : Line p, (T ∩ linePts p ℓ).card * ((T ∩ linePts p ℓ).card - 1) =
      T.card * (T.card - 1) := by
  have h1 : ∀ ℓ : Line p,
      (T ∩ linePts p ℓ).card * ((T ∩ linePts p ℓ).card - 1) =
        ∑ q ∈ T.offDiag, if onLine p q.1 ℓ ∧ onLine p q.2 ℓ then 1 else 0 := by
    intro ℓ
    rw [← card_offDiag_eq_mul_pred, ← card_filter]
    congr 1
    ext ⟨x, y⟩
    simp only [mem_offDiag, mem_inter, linePts, mem_filter, mem_univ, true_and]
    tauto
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ q ∈ T.offDiag,
      (∑ ℓ : Line p, if onLine p q.1 ℓ ∧ onLine p q.2 ℓ then 1 else 0) = 1 := by
    intro q hq
    obtain ⟨ℓ₀, hℓ₀, huniq⟩ := existsUnique_line (mem_offDiag.mp hq).2.2
    rw [Finset.sum_eq_single ℓ₀]
    · simp [hℓ₀]
    · intro ℓ _ hne
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro h; exact hne (huniq ℓ h)
    · intro h; exact (h (mem_univ ℓ₀)).elim
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_one, card_offDiag_eq_mul_pred]

lemma sum_trace_sq {p : ℕ} [Fact p.Prime] (T : Finset (Pt p)) :
    ∑ ℓ : Line p, (T ∩ linePts p ℓ).card ^ 2 = T.card * (T.card + p) := by
  have hsq : ∀ n : ℕ, n ^ 2 = n * (n - 1) + n := by
    intro n; cases n with
    | zero => simp
    | succ k => simp [Nat.mul_succ, sq]
  calc
    ∑ ℓ : Line p, (T ∩ linePts p ℓ).card ^ 2
        = ∑ ℓ : Line p,
            ((T ∩ linePts p ℓ).card * ((T ∩ linePts p ℓ).card - 1) +
              (T ∩ linePts p ℓ).card) := by
          refine sum_congr rfl fun ℓ _ => hsq _
    _ = T.card * (T.card - 1) + T.card * (p + 1) := by
          rw [sum_add_distrib, sum_trace_mul_pred, sum_trace_card]
    _ = T.card * (T.card + p) := by
          cases hT : T.card with
          | zero => simp
          | succ k => simp; ring

/-! ### Part 2: Short traces via discrete Cauchy-Schwarz -/

lemma sq_sum_le_card_mul_sum_sq_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have h : (∑ i ∈ s, (f i : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
        2 * ((s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 - (∑ i ∈ s, (f i : ℤ)) ^ 2) := by
      have hsub : ∀ i j : ι, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
          (f i : ℤ) ^ 2 - 2 * ((f i : ℤ) * (f j : ℤ)) + (f j : ℤ) ^ 2 := fun _ _ => by ring
      simp_rw [hsub, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  exact_mod_cast h

lemma card_short_traces {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (T : Finset (Pt p))
    (hlo : 2 * p ≤ T.card) (hhi : T.card ≤ 4 * p) :
    p * p / 12 ≤ (Finset.univ.filter (fun ℓ : Line p =>
      2 ≤ (T ∩ linePts p ℓ).card ∧ (T ∩ linePts p ℓ).card ≤ 47)).card := by
  let j : Line p → ℕ := fun ℓ => (T ∩ linePts p ℓ).card
  let Nset := Finset.univ.filter (fun ℓ : Line p => 2 ≤ j ℓ)
  let Lset := Finset.univ.filter (fun ℓ : Line p => 48 ≤ j ℓ)
  let Sset := Finset.univ.filter (fun ℓ : Line p => 2 ≤ j ℓ ∧ j ℓ ≤ 47)
  have hsum_all : ∑ ℓ : Line p, j ℓ = T.card * (p + 1) := sum_trace_card T
  have hsum_sq : ∑ ℓ : Line p, j ℓ ^ 2 = T.card * (T.card + p) := sum_trace_sq T
  have hcompl : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Line p => ¬ (2 ≤ j ℓ)), j ℓ ≤ p * p + p := by
    calc
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Line p => ¬ (2 ≤ j ℓ)), j ℓ
          ≤ ∑ _ℓ ∈ Finset.univ.filter (fun ℓ : Line p => ¬ (2 ≤ j ℓ)), 1 := by
            refine sum_le_sum fun ℓ hℓ => ?_
            have := (mem_filter.mp hℓ).2; omega
      _ ≤ (Finset.univ : Finset (Line p)).card := by
            rw [sum_const, smul_eq_mul, mul_one]; exact card_filter_le _ _
      _ = p * p + p := by rw [card_univ, card_line_type]
  have hsplit : ∑ ℓ ∈ Nset, j ℓ +
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Line p => ¬ (2 ≤ j ℓ)), j ℓ = T.card * (p + 1) := by
    rw [Finset.sum_filter_add_sum_filter_not, hsum_all]
  have hNsum : (p + 1) * (T.card - p) ≤ ∑ ℓ ∈ Nset, j ℓ := by
    have h1 : (p + 1) * (T.card - p) + (p * p + p) = T.card * (p + 1) := by
      zify [show p ≤ T.card by omega]; ring
    omega
  have hCS : (∑ ℓ ∈ Nset, j ℓ) ^ 2 ≤ Nset.card * (T.card * (T.card + p)) := by
    calc
      (∑ ℓ ∈ Nset, j ℓ) ^ 2
          ≤ Nset.card * ∑ ℓ ∈ Nset, j ℓ ^ 2 := sq_sum_le_card_mul_sum_sq_nat Nset j
      _ ≤ Nset.card * ∑ ℓ : Line p, j ℓ ^ 2 :=
            Nat.mul_le_mul_left _ (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
      _ = Nset.card * (T.card * (T.card + p)) := by rw [hsum_sq]
  have hNcard : (p + 1) ^ 2 ≤ 6 * Nset.card := by
    have h1 : ((p + 1) * (T.card - p)) ^ 2 ≤ Nset.card * (T.card * (T.card + p)) :=
      le_trans (Nat.pow_le_pow_left hNsum 2) hCS
    have h2 : T.card ≤ 2 * (T.card - p) := by omega
    have h3 : 2 * (T.card + p) ≤ 3 * T.card := by omega
    have h4 : (p + 1) ^ 2 * T.card ^ 2 ≤ 4 * ((p + 1) * (T.card - p)) ^ 2 := by
      have : (p + 1) * T.card ≤ 2 * ((p + 1) * (T.card - p)) := by
        calc (p + 1) * T.card ≤ (p + 1) * (2 * (T.card - p)) := Nat.mul_le_mul_left _ h2
          _ = 2 * ((p + 1) * (T.card - p)) := by ring
      calc (p + 1) ^ 2 * T.card ^ 2 = ((p + 1) * T.card) ^ 2 := by ring
        _ ≤ (2 * ((p + 1) * (T.card - p))) ^ 2 := Nat.pow_le_pow_left this 2
        _ = 4 * ((p + 1) * (T.card - p)) ^ 2 := by ring
    have h5 : 4 * (Nset.card * (T.card * (T.card + p))) ≤ 6 * Nset.card * T.card ^ 2 := by
      calc 4 * (Nset.card * (T.card * (T.card + p)))
          = 2 * Nset.card * T.card * (2 * (T.card + p)) := by ring
        _ ≤ 2 * Nset.card * T.card * (3 * T.card) := Nat.mul_le_mul_left _ h3
        _ = 6 * Nset.card * T.card ^ 2 := by ring
    have h6 : (p + 1) ^ 2 * T.card ^ 2 ≤ 6 * Nset.card * T.card ^ 2 :=
      le_trans h4 (le_trans (Nat.mul_le_mul_left 4 h1) h5)
    have hTpos : 0 < T.card ^ 2 := by
      have : 0 < T.card := by omega
      positivity
    exact Nat.le_of_mul_le_mul_right h6 hTpos
  have hLcard : 12 * Lset.card ≤ p * (p + 1) := by
    have h1 : 48 * Lset.card ≤ ∑ ℓ ∈ Lset, j ℓ := by
      calc 48 * Lset.card = ∑ _ℓ ∈ Lset, 48 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ ℓ ∈ Lset, j ℓ := sum_le_sum fun ℓ hℓ => (mem_filter.mp hℓ).2
    have h2 : ∑ ℓ ∈ Lset, j ℓ ≤ T.card * (p + 1) := by
      rw [← hsum_all]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have h3 : T.card * (p + 1) ≤ 4 * (p * (p + 1)) := by
      calc T.card * (p + 1) ≤ (4 * p) * (p + 1) := Nat.mul_le_mul_right _ hhi
        _ = 4 * (p * (p + 1)) := by ring
    omega
  have hpart : Sset.card + Lset.card = Nset.card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext ℓ; simp only [Sset, Lset, Nset, mem_union, mem_filter, mem_univ, true_and]; omega
    · rw [Finset.disjoint_left]
      intro ℓ h1 h2
      have := (mem_filter.mp h1).2
      have := (mem_filter.mp h2).2
      omega
  have hS12 : (p + 1) ^ 2 ≤ 12 * Sset.card := by
    have : p * (p + 1) ≤ (p + 1) ^ 2 := by nlinarith
    nlinarith
  have hpp : p * p ≤ 12 * Sset.card := by nlinarith
  exact Nat.div_le_of_le_mul (by change p * p ≤ 12 * Sset.card; exact hpp)

/-! ### Part 3: Existence of a marking with no admissible medium set -/

abbrev LineMark (p w : ℕ) [NeZero p] (ℓ : Line p) :=
  { s : Finset (Pt p) // s ∈ (linePts p ℓ).powersetCard w }

abbrev Marking (p w : ℕ) [NeZero p] := ∀ ℓ : Line p, LineMark p w ℓ

def Admissible {p w : ℕ} [NeZero p] (𝔪 : Marking p w) (T : Finset (Pt p)) : Prop :=
  ∀ ℓ : Line p, 2 ≤ (T ∩ linePts p ℓ).card → (T ∩ (𝔪 ℓ).1).Nonempty

instance {p w : ℕ} [NeZero p] (𝔪 : Marking p w) (T : Finset (Pt p)) :
    Decidable (Admissible 𝔪 T) :=
  inferInstanceAs (Decidable (∀ ℓ : Line p, 2 ≤ (T ∩ linePts p ℓ).card → (T ∩ (𝔪 ℓ).1).Nonempty))

lemma card_lineMark {p w : ℕ} [NeZero p] (ℓ : Line p) :
    Fintype.card (LineMark p w ℓ) = p.choose w := by
  rw [Fintype.card_coe, card_powersetCard, card_linePts]

lemma card_markings_containing {p w : ℕ} [NeZero p] (hw : 1 ≤ w) (ℓ : Line p)
    {x : Pt p} (hx : x ∈ linePts p ℓ) :
    (Finset.univ.filter (fun m : LineMark p w ℓ => x ∈ m.1)).card =
      (p - 1).choose (w - 1) := by
  let A := Finset.univ.filter (fun m : LineMark p w ℓ => x ∈ m.1)
  let B := ((linePts p ℓ).erase x).powersetCard (w - 1)
  have hcard : A.card = B.card := by
    refine Finset.card_bij (fun m _ => m.1.erase x) ?_ ?_ ?_
    · intro m hm
      have hmem := m.2
      have hxm : x ∈ m.1 := (mem_filter.mp hm).2
      rw [mem_powersetCard] at hmem ⊢
      refine ⟨?_, ?_⟩
      · intro y hy
        exact mem_erase.mpr ⟨(mem_erase.mp hy).1, hmem.1 (mem_erase.mp hy).2⟩
      · rw [card_erase_of_mem hxm, hmem.2]
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 : x ∈ m₁.1 := (mem_filter.mp hm₁).2
      have h2 : x ∈ m₂.1 := (mem_filter.mp hm₂).2
      apply Subtype.ext
      rw [← insert_erase h1, ← insert_erase h2, heq]
    · intro s hs
      rw [mem_powersetCard] at hs
      have hxnot : x ∉ s := fun h => (mem_erase.mp (hs.1 h)).1 rfl
      have hmem : insert x s ∈ (linePts p ℓ).powersetCard w := by
        rw [mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro y hy
          rcases mem_insert.mp hy with rfl | hys
          · exact hx
          · exact (mem_erase.mp (hs.1 hys)).2
        · rw [card_insert_of_notMem hxnot, hs.2]; omega
      refine ⟨⟨insert x s, hmem⟩, ?_, erase_insert hxnot⟩
      simp [A]
  rw [hcard, card_powersetCard, card_erase_of_mem hx, card_linePts]

lemma line_hit_bound {p w : ℕ} [NeZero p] (hw : 1 ≤ w) (ℓ : Line p)
    (T : Finset (Pt p)) (hT : (T ∩ linePts p ℓ).card ≤ 47) :
    p * (Finset.univ.filter (fun m : LineMark p w ℓ => (T ∩ m.1).Nonempty)).card ≤
      47 * w * p.choose w := by
  let H := Finset.univ.filter (fun m : LineMark p w ℓ => (T ∩ m.1).Nonempty)
  have hsub : H ⊆ (T ∩ linePts p ℓ).biUnion
      (fun x => Finset.univ.filter (fun m : LineMark p w ℓ => x ∈ m.1)) := by
    intro m hm
    obtain ⟨x, hx⟩ := (mem_filter.mp hm).2
    have hxm : x ∈ m.1 := (mem_inter.mp hx).2
    have hxl : x ∈ linePts p ℓ := (mem_powersetCard.mp m.2).1 hxm
    exact mem_biUnion.mpr ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, hxl⟩,
      mem_filter.mpr ⟨mem_univ _, hxm⟩⟩
  have hcard : H.card ≤ (T ∩ linePts p ℓ).card * (p - 1).choose (w - 1) := by
    calc H.card
        ≤ ((T ∩ linePts p ℓ).biUnion
            (fun x => Finset.univ.filter (fun m : LineMark p w ℓ => x ∈ m.1))).card :=
          card_le_card hsub
      _ ≤ ∑ x ∈ T ∩ linePts p ℓ,
            (Finset.univ.filter (fun m : LineMark p w ℓ => x ∈ m.1)).card :=
          card_biUnion_le
      _ = ∑ _x ∈ T ∩ linePts p ℓ, (p - 1).choose (w - 1) :=
          sum_congr rfl fun x hx => card_markings_containing hw ℓ (mem_inter.mp hx).2
      _ = (T ∩ linePts p ℓ).card * (p - 1).choose (w - 1) := by rw [sum_const, smul_eq_mul]
  have hid : p * (p - 1).choose (w - 1) = w * p.choose w := by
    obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
    obtain ⟨w', hw'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
    subst hp' hw'
    simpa [Nat.succ_eq_add_one, mul_comm] using Nat.add_one_mul_choose_eq p' w'
  calc p * H.card
      ≤ p * ((T ∩ linePts p ℓ).card * (p - 1).choose (w - 1)) := Nat.mul_le_mul_left _ hcard
    _ = (T ∩ linePts p ℓ).card * (p * (p - 1).choose (w - 1)) := by ring
    _ = (T ∩ linePts p ℓ).card * (w * p.choose w) := by rw [hid]
    _ ≤ 47 * (w * p.choose w) := Nat.mul_le_mul_right _ hT
    _ = 47 * w * p.choose w := by ring

lemma admissible_count_bound {p w : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hw : 1 ≤ w)
    (T : Finset (Pt p)) (hlo : 2 * p ≤ T.card) (hhi : T.card ≤ 4 * p) :
    p ^ (p * p / 12) * (Finset.univ.filter (fun 𝔪 : Marking p w => Admissible 𝔪 T)).card ≤
      (47 * w) ^ (p * p / 12) * Fintype.card (Marking p w) := by
  let Sset := Finset.univ.filter (fun ℓ : Line p =>
    2 ≤ (T ∩ linePts p ℓ).card ∧ (T ∩ linePts p ℓ).card ≤ 47)
  have hS : p * p / 12 ≤ Sset.card := card_short_traces hp T hlo hhi
  obtain ⟨S₀, hS₀sub, hS₀card⟩ := exists_subset_card_eq hS
  let hit : ∀ ℓ : Line p, Finset (LineMark p w ℓ) := fun ℓ =>
    if ℓ ∈ S₀ then Finset.univ.filter (fun m : LineMark p w ℓ => (T ∩ m.1).Nonempty)
    else Finset.univ
  have hsub : Finset.univ.filter (fun 𝔪 : Marking p w => Admissible 𝔪 T) ⊆
      Fintype.piFinset hit := by
    intro 𝔪 h𝔪
    have hadm : Admissible 𝔪 T := (mem_filter.mp h𝔪).2
    rw [Fintype.mem_piFinset]
    intro ℓ
    by_cases hℓ : ℓ ∈ S₀
    · simp only [hit, if_pos hℓ, mem_filter, mem_univ, true_and]
      exact hadm ℓ (mem_filter.mp (hS₀sub hℓ)).2.1
    · simp [hit, if_neg hℓ]
  have hpi_card : (Fintype.piFinset hit).card = ∏ ℓ : Line p, (hit ℓ).card :=
    Fintype.card_piFinset hit
  have htot : Fintype.card (Marking p w) = ∏ ℓ : Line p, p.choose w := by
    rw [Fintype.card_pi]
    refine prod_congr rfl fun ℓ _ => card_lineMark ℓ
  have hprod :
      (∏ ℓ : Line p, (if ℓ ∈ S₀ then p else 1)) * (∏ ℓ : Line p, (hit ℓ).card) ≤
        (∏ ℓ : Line p, (if ℓ ∈ S₀ then 47 * w else 1)) * (∏ ℓ : Line p, p.choose w) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun ℓ _ => ?_
    by_cases hℓ : ℓ ∈ S₀
    · simp only [hit, if_pos hℓ]
      have hT47 : (T ∩ linePts p ℓ).card ≤ 47 := (mem_filter.mp (hS₀sub hℓ)).2.2
      have hb := line_hit_bound hw ℓ T hT47
      linarith
    · simp only [hit, if_neg hℓ, one_mul, card_univ, card_lineMark, le_refl]
  have hpow1 : ∏ ℓ : Line p, (if ℓ ∈ S₀ then p else 1) = p ^ (p * p / 12) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have : Finset.univ.filter (fun ℓ : Line p => ℓ ∈ S₀) = S₀ := by ext; simp
    rw [this, hS₀card]
  have hpow2 : ∏ ℓ : Line p, (if ℓ ∈ S₀ then 47 * w else 1) = (47 * w) ^ (p * p / 12) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have : Finset.univ.filter (fun ℓ : Line p => ℓ ∈ S₀) = S₀ := by ext; simp
    rw [this, hS₀card]
  calc p ^ (p * p / 12) * (Finset.univ.filter (fun 𝔪 : Marking p w => Admissible 𝔪 T)).card
      ≤ p ^ (p * p / 12) * (Fintype.piFinset hit).card :=
        Nat.mul_le_mul_left _ (card_le_card hsub)
    _ = (∏ ℓ : Line p, (if ℓ ∈ S₀ then p else 1)) * (∏ ℓ : Line p, (hit ℓ).card) := by
        rw [hpow1, hpi_card]
    _ ≤ (∏ ℓ : Line p, (if ℓ ∈ S₀ then 47 * w else 1)) * (∏ ℓ : Line p, p.choose w) := hprod
    _ = (47 * w) ^ (p * p / 12) * Fintype.card (Marking p w) := by rw [hpow2, htot]

lemma nat_choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ m =>
      have h1 : (m + 1) * m.choose k = (k + 1) * (m + 1).choose (k + 1) := by
        simpa [mul_comm] using Nat.add_one_mul_choose_eq m k
      have h2 : (m + 1).choose (k + 1) ≤ (m + 1) * m.choose k := by
        calc (m + 1).choose (k + 1) ≤ (k + 1) * (m + 1).choose (k + 1) :=
              Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
          _ = (m + 1) * m.choose k := h1.symm
      calc (m + 1).choose (k + 1) ≤ (m + 1) * m.choose k := h2
        _ ≤ (m + 1) * m ^ k := Nat.mul_le_mul_left _ (ih m)
        _ ≤ (m + 1) * (m + 1) ^ k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) k)
        _ = (m + 1) ^ (k + 1) := by rw [pow_succ']

lemma exists_good_marking {p : ℕ} [Fact p.Prime] (hp : 10 ^ 8 ≤ p) :
    let w := Nat.sqrt (2 * p) + 2
    ∃ 𝔪 : Marking p w, ∀ T : Finset (Pt p), 2 * p ≤ T.card → T.card ≤ 4 * p → ¬ Admissible 𝔪 T := by
  intro w
  have hw1 : 1 ≤ w := by dsimp only [w]; omega
  have hp5 : 5 ≤ p := by omega
  have hsqrt_le : Nat.sqrt (2 * p) * Nat.sqrt (2 * p) ≤ 2 * p := Nat.sqrt_le (2 * p)
  have hw_sq : w * w ≤ 3 * p := by
    have hs : Nat.sqrt (2 * p) ≤ p / 8 := by
      by_contra h
      push Not at h
      have hmul : (p / 8 + 1) * (p / 8 + 1) ≤ Nat.sqrt (2 * p) * Nat.sqrt (2 * p) :=
        Nat.mul_le_mul h h
      have hdiv : p ≤ 8 * (p / 8 + 1) := by omega
      have hge : 12500000 ≤ p / 8 := by omega
      nlinarith
    dsimp only [w]; nlinarith
  have h47w4 : (47 * w) ^ 4 ≤ p ^ 3 := by
    have h1 : (47 * w) ^ 2 ≤ 47 ^ 2 * (3 * p) := by
      calc (47 * w) ^ 2 = 47 ^ 2 * (w * w) := by ring
        _ ≤ 47 ^ 2 * (3 * p) := Nat.mul_le_mul_left _ hw_sq
    calc (47 * w) ^ 4 = ((47 * w) ^ 2) ^ 2 := by ring
      _ ≤ (47 ^ 2 * (3 * p)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 43917129 * p ^ 2 := by ring
      _ ≤ p * p ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = p ^ 3 := by ring
  have h47w1 : 47 * w ≤ p := by
    by_contra h
    push Not at h
    have : p ^ 4 < (47 * w) ^ 4 := Nat.pow_lt_pow_left h (by omega)
    have : p ^ 3 < p ^ 4 := by
      calc p ^ 3 = p ^ 3 * 1 := (mul_one _).symm
        _ < p ^ 3 * p := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        _ = p ^ 4 := by ring
    omega
  let K := p * p / 12
  let Med := (Finset.univ : Finset (Finset (Pt p))).filter
    (fun T => 2 * p ≤ T.card ∧ T.card ≤ 4 * p)
  have hMed_card : Med.card < p ^ (8 * p + 2) := by
    have hsub : Med ⊆ (Finset.Icc (2 * p) (4 * p)).biUnion
        (fun t => (Finset.univ : Finset (Pt p)).powersetCard t) := by
      intro T hT
      have h := (mem_filter.mp hT).2
      exact mem_biUnion.mpr ⟨T.card, mem_Icc.mpr h, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
    have h1 : Med.card ≤ (2 * p + 1) * p ^ (8 * p) := by
      calc Med.card
          ≤ ((Finset.Icc (2 * p) (4 * p)).biUnion
              (fun t => (Finset.univ : Finset (Pt p)).powersetCard t)).card := card_le_card hsub
        _ ≤ ∑ t ∈ Finset.Icc (2 * p) (4 * p),
              ((Finset.univ : Finset (Pt p)).powersetCard t).card := card_biUnion_le
        _ ≤ ∑ _t ∈ Finset.Icc (2 * p) (4 * p), p ^ (8 * p) := by
            refine sum_le_sum fun t ht => ?_
            rw [card_powersetCard, card_univ, Fintype.card_prod, ZMod.card]
            have ht4 : t ≤ 4 * p := (mem_Icc.mp ht).2
            calc (p * p).choose t ≤ (p * p) ^ t := nat_choose_le_pow _ _
              _ ≤ (p * p) ^ (4 * p) := Nat.pow_le_pow_right (by positivity) ht4
              _ = (p ^ 2) ^ (4 * p) := by rw [sq]
              _ = p ^ (8 * p) := by rw [← pow_mul]; ring_nf
        _ = (2 * p + 1) * p ^ (8 * p) := by
            rw [sum_const, smul_eq_mul, Nat.card_Icc]; congr 1; omega
    have h2 : 2 * p + 1 < p ^ 2 := by nlinarith
    calc Med.card ≤ (2 * p + 1) * p ^ (8 * p) := h1
      _ < p ^ 2 * p ^ (8 * p) := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
      _ = p ^ (8 * p + 2) := by rw [← pow_add, add_comm]
  have hpow_cmp : p ^ (8 * p + 2) * (47 * w) ^ K ≤ p ^ K := by
    let q := K / 4
    let r := K % 4
    have hKqr : K = 4 * q + r := (Nat.div_add_mod K 4).symm
    have hbound1 : (47 * w) ^ K ≤ p ^ (3 * q + r) := by
      calc (47 * w) ^ K = (47 * w) ^ (4 * q + r) := by rw [hKqr]
        _ = ((47 * w) ^ 4) ^ q * (47 * w) ^ r := by rw [pow_add, pow_mul]
        _ ≤ (p ^ 3) ^ q * p ^ r :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h47w4 q) (Nat.pow_le_pow_left h47w1 r)
        _ = p ^ (3 * q + r) := by rw [← pow_mul, ← pow_add]
    have h8q : 8 * p + 2 ≤ q := by
      have hKlo : p * p / 12 ≥ 8 * 10 ^ 14 := by
        have : p * p ≥ 10 ^ 16 := by nlinarith
        omega
      have : 48 * (8 * p + 2) + 48 ≤ p * p := by nlinarith
      dsimp only [q, K]; omega
    calc p ^ (8 * p + 2) * (47 * w) ^ K
        ≤ p ^ (8 * p + 2) * p ^ (3 * q + r) := Nat.mul_le_mul_left _ hbound1
      _ = p ^ (8 * p + 2 + 3 * q + r) := by rw [← pow_add]; ring_nf
      _ ≤ p ^ (4 * q + r) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = p ^ K := by rw [← hKqr]
  let Bad := Med.biUnion (fun T => Finset.univ.filter (fun 𝔪 : Marking p w => Admissible 𝔪 T))
  have hBad_lt : Bad.card < Fintype.card (Marking p w) := by
    have hMpos : 0 < Fintype.card (Marking p w) := by
      rw [Fintype.card_pi]
      refine Finset.prod_pos fun ℓ _ => ?_
      rw [card_lineMark]
      have hwp : w ≤ p := by nlinarith
      exact Nat.choose_pos hwp
    have h1 : p ^ K * Bad.card ≤ Med.card * ((47 * w) ^ K * Fintype.card (Marking p w)) := by
      calc p ^ K * Bad.card
          ≤ p ^ K * ∑ T ∈ Med,
              (Finset.univ.filter (fun 𝔪 : Marking p w => Admissible 𝔪 T)).card :=
            Nat.mul_le_mul_left _ card_biUnion_le
        _ = ∑ T ∈ Med,
              p ^ K * (Finset.univ.filter (fun 𝔪 : Marking p w => Admissible 𝔪 T)).card := by
            rw [Finset.mul_sum]
        _ ≤ ∑ _T ∈ Med, (47 * w) ^ K * Fintype.card (Marking p w) := by
            refine sum_le_sum fun T hT => ?_
            have h := (mem_filter.mp hT).2
            exact admissible_count_bound hp5 hw1 T h.1 h.2
        _ = Med.card * ((47 * w) ^ K * Fintype.card (Marking p w)) := by
            rw [sum_const, smul_eq_mul]
    have h2 : p ^ K * Bad.card < p ^ K * Fintype.card (Marking p w) := by
      have h47pos : 0 < (47 * w) ^ K := by positivity
      calc p ^ K * Bad.card
          ≤ Med.card * ((47 * w) ^ K * Fintype.card (Marking p w)) := h1
        _ < p ^ (8 * p + 2) * ((47 * w) ^ K * Fintype.card (Marking p w)) :=
            Nat.mul_lt_mul_of_pos_right hMed_card (Nat.mul_pos h47pos hMpos)
        _ = (p ^ (8 * p + 2) * (47 * w) ^ K) * Fintype.card (Marking p w) := by ring
        _ ≤ p ^ K * Fintype.card (Marking p w) := Nat.mul_le_mul_right _ hpow_cmp
    exact Nat.lt_of_mul_lt_mul_left h2
  have hne : (Finset.univ \ Bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Marking p w)) ⊆ Bad := sdiff_eq_empty_iff_subset.mp hemp
    have hle := card_le_card hsub
    rw [card_univ] at hle
    omega
  obtain ⟨𝔪, h𝔪⟩ := hne
  refine ⟨𝔪, fun T hlo hhi hadm => ?_⟩
  have hnotBad : 𝔪 ∉ Bad := (mem_sdiff.mp h𝔪).2
  apply hnotBad
  exact mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_univ _, hlo, hhi⟩,
    mem_filter.mpr ⟨mem_univ _, hadm⟩⟩

/-! ### Part 4: Ground set, antichain family S, and vanishing coefficients -/

inductive Elem (p : ℕ) where
  | pt : Pt p → Elem p
  | pair : Line p → Fin (p - 1) → Elem p
  | line : Line p → Elem p
  | bot : Elem p
  deriving DecidableEq

/-- A choice of p - 1 distinct 2-element subsets of the marked set on each line. -/
structure PairConfig (p w : ℕ) [NeZero p] (𝔪 : Marking p w) where
  pairSet : Line p → Fin (p - 1) → Finset (Pt p)
  sub_mark : ∀ ℓ z, pairSet ℓ z ⊆ (𝔪 ℓ).1
  card_two : ∀ ℓ z, (pairSet ℓ z).card = 2
  inj : ∀ ℓ, Function.Injective (pairSet ℓ)

lemma exists_pairConfig {p w : ℕ} [NeZero p] (𝔪 : Marking p w)
    (hchoose : p - 1 ≤ w.choose 2) : Nonempty (PairConfig p w 𝔪) := by
  have hex : ∀ ℓ : Line p, ∃ f : Fin (p - 1) → Finset (Pt p),
      (∀ z, f z ⊆ (𝔪 ℓ).1) ∧ (∀ z, (f z).card = 2) ∧ Function.Injective f := by
    intro ℓ
    have hc : p - 1 ≤ ((𝔪 ℓ).1.powersetCard 2).card := by
      rw [card_powersetCard, (mem_powersetCard.mp (𝔪 ℓ).2).2]; exact hchoose
    obtain ⟨U, hUsub, hUcard⟩ := exists_subset_card_eq hc
    let e : U ≃ Fin (p - 1) := U.equivFinOfCardEq hUcard
    refine ⟨fun z => (e.symm z).1, ?_, ?_, ?_⟩
    · intro z; exact (mem_powersetCard.mp (hUsub (e.symm z).2)).1
    · intro z; exact (mem_powersetCard.mp (hUsub (e.symm z).2)).2
    · intro z₁ z₂ h; exact e.symm.injective (Subtype.ext h)
  choose f hf1 hf2 hf3 using hex
  exact ⟨⟨f, hf1, hf2, hf3⟩⟩

def memFam {p w : ℕ} [NeZero p] {𝔪 : Marking p w} (cfg : PairConfig p w 𝔪)
    (x : Pt p) : Elem p → Prop
  | Elem.pt y => y = x
  | Elem.pair ℓ z => x ∈ cfg.pairSet ℓ z
  | Elem.line ℓ => onLine p x ℓ
  | Elem.bot => True

instance {p w : ℕ} [NeZero p] {𝔪 : Marking p w} (cfg : PairConfig p w 𝔪)
    (x : Pt p) (a : Elem p) : Decidable (memFam cfg x a) := by
  cases a with
  | pt y => exact inferInstanceAs (Decidable (y = x))
  | pair ℓ z => exact inferInstanceAs (Decidable (x ∈ cfg.pairSet ℓ z))
  | line ℓ => exact inferInstanceAs (Decidable (onLine p x ℓ))
  | bot => exact isTrue trivial

def allElems (p : ℕ) [NeZero p] : Finset (Elem p) :=
  ((Finset.univ : Finset (Pt p)).image Elem.pt ∪
    ((Finset.univ : Finset (Line p × Fin (p - 1))).image fun q => Elem.pair q.1 q.2)) ∪
    ((Finset.univ : Finset (Line p)).image Elem.line ∪ {Elem.bot})

lemma mem_allElems {p : ℕ} [NeZero p] (a : Elem p) : a ∈ allElems p := by
  cases a with
  | pt y =>
    simp [allElems]
  | pair ℓ z =>
    simp only [allElems, mem_union, mem_image, mem_univ, true_and, mem_singleton]
    left; right; exact ⟨(ℓ, z), rfl⟩
  | line _ℓ =>
    simp [allElems]
  | bot =>
    simp [allElems]

def famPt {p w : ℕ} [NeZero p] {𝔪 : Marking p w} (cfg : PairConfig p w 𝔪)
    (x : Pt p) : Finset (Elem p) :=
  (allElems p).filter (fun a => memFam cfg x a)

lemma mem_famPt {p w : ℕ} [NeZero p] {𝔪 : Marking p w} (cfg : PairConfig p w 𝔪)
    (x : Pt p) (a : Elem p) : a ∈ famPt cfg x ↔ memFam cfg x a := by
  simp [famPt, mem_allElems]

def famS {p w : ℕ} [NeZero p] {𝔪 : Marking p w} (cfg : PairConfig p w 𝔪)
    (e : Fin (p * p) ≃ Pt p) (i : Fin (p * p)) : Finset (Elem p) :=
  famPt cfg (e i)

lemma famS_antichain {p w : ℕ} [NeZero p] {𝔪 : Marking p w} (cfg : PairConfig p w 𝔪)
    (e : Fin (p * p) ≃ Pt p) :
    ∀ i j : Fin (p * p), i ≠ j → ¬ famS cfg e i ⊆ famS cfg e j := by
  intro i j hij hsub
  have h1 : Elem.pt (e i) ∈ famS cfg e i := (mem_famPt cfg (e i) _).mpr rfl
  have h2 : Elem.pt (e i) ∈ famS cfg e j := hsub h1
  have h3 : e i = e j := (mem_famPt cfg (e j) _).mp h2
  exact hij (e.injective h3)

lemma biUnion_famS {p w : ℕ} [NeZero p] {𝔪 : Marking p w} (cfg : PairConfig p w 𝔪)
    (e : Fin (p * p) ≃ Pt p) :
    Finset.univ.biUnion (famS cfg e) = allElems p := by
  ext a
  simp only [mem_biUnion, mem_univ, true_and, famS, mem_famPt, mem_allElems, iff_true]
  cases a with
  | pt y =>
    exact ⟨e.symm y, by simp [memFam]⟩
  | pair ℓ z =>
    have hne : (cfg.pairSet ℓ z).Nonempty :=
      Finset.card_pos.mp (by rw [cfg.card_two]; omega)
    obtain ⟨x, hx⟩ := hne
    exact ⟨e.symm x, by simp [memFam, hx]⟩
  | line _ℓ =>
    have hne : (linePts p _ℓ).Nonempty :=
      Finset.card_pos.mp (by rw [card_linePts]; exact Nat.pos_of_ne_zero (NeZero.ne p))
    obtain ⟨x, hx⟩ := hne
    exact ⟨e.symm x, by simpa [memFam, linePts] using hx⟩
  | bot =>
    exact ⟨e.symm (0, 0), trivial⟩

def pairDown {p : ℕ} (ℓ : Line p) (z : Fin (p - 1)) : Finset (Elem p) :=
  {Elem.pair ℓ z, Elem.line ℓ, Elem.bot}

def lineDown {p : ℕ} (ℓ : Line p) : Finset (Elem p) :=
  {Elem.line ℓ, Elem.bot}

def botDown {p : ℕ} : Finset (Elem p) :=
  {Elem.bot}

lemma pairSet_sub_line {p w : ℕ} [NeZero p] {𝔪 : Marking p w} (cfg : PairConfig p w 𝔪)
    (ℓ : Line p) (z : Fin (p - 1)) {x : Pt p} (hx : x ∈ cfg.pairSet ℓ z) :
    onLine p x ℓ := by
  have hm : x ∈ (𝔪 ℓ).1 := cfg.sub_mark ℓ z hx
  have hl : x ∈ linePts p ℓ := (mem_powersetCard.mp (𝔪 ℓ).2).1 hm
  exact (mem_filter.mp hl).2

lemma intersection_classify {p w : ℕ} [Fact p.Prime] {𝔪 : Marking p w}
    (cfg : PairConfig p w 𝔪) (e : Fin (p * p) ≃ Pt p)
    {I : Finset (Fin (p * p))} (hI : I.Nonempty) :
    (∃ x : Pt p, I = {e.symm x} ∧ intersection (famS cfg e) I = famPt cfg x) ∨
    (∃ (ℓ : Line p) (z : Fin (p - 1)),
      I.image e = cfg.pairSet ℓ z ∧ intersection (famS cfg e) I = pairDown ℓ z) ∨
    (∃ ℓ : Line p,
      2 ≤ I.card ∧ (∀ i ∈ I, onLine p (e i) ℓ) ∧
      (∀ z : Fin (p - 1), I.image e ≠ cfg.pairSet ℓ z) ∧
      intersection (famS cfg e) I = lineDown ℓ) ∨
    (intersection (famS cfg e) I = botDown) := by
  have hmem : ∀ a : Elem p,
      a ∈ intersection (famS cfg e) I ↔ ∀ i ∈ I, memFam cfg (e i) a := by
    intro a
    simp only [intersection, biUnion_famS, mem_filter, mem_allElems, true_and, famS, mem_famPt]
  by_cases h1 : I.card = 1
  · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp h1
    left
    refine ⟨e i₀, by simp, ?_⟩
    ext a; simp [hmem, mem_famPt]
  · have hge2 : 2 ≤ I.card := by
      have := Finset.card_pos.mpr hI; omega
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
    have hxy : e i₁ ≠ e i₂ := fun h => hne (e.injective h)
    obtain ⟨ℓ₀, ⟨hx₁, hx₂⟩, huniq⟩ := existsUnique_line hxy
    by_cases hcol : ∀ i ∈ I, onLine p (e i) ℓ₀
    · by_cases hpair : ∃ z : Fin (p - 1), I.image e = cfg.pairSet ℓ₀ z
      · obtain ⟨z₀, hz₀⟩ := hpair
        right; left
        refine ⟨ℓ₀, z₀, hz₀, ?_⟩
        ext a
        rw [hmem]
        simp only [pairDown, mem_insert, mem_singleton]
        cases a with
        | pt y =>
          simp only [memFam, reduceCtorEq, or_self, iff_false]
          intro hall
          exact hxy ((hall i₁ hi₁).symm.trans (hall i₂ hi₂))
        | pair ℓ z =>
          simp only [memFam, Elem.pair.injEq, reduceCtorEq, or_false]
          constructor
          · intro hall
            have hsub : I.image e ⊆ cfg.pairSet ℓ z := by
              intro x hx
              obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
              exact hall i hi
            have hcard_eq : (I.image e).card = 2 := by rw [hz₀, cfg.card_two]
            have hset_eq : I.image e = cfg.pairSet ℓ z :=
              Finset.eq_of_subset_of_card_le hsub (by rw [cfg.card_two, hcard_eq])
            have hℓ : ℓ = ℓ₀ := by
              refine huniq ℓ ⟨pairSet_sub_line cfg ℓ z (hall i₁ hi₁),
                pairSet_sub_line cfg ℓ z (hall i₂ hi₂)⟩
            subst hℓ
            exact ⟨rfl, cfg.inj ℓ (hset_eq.symm.trans hz₀)⟩
          · rintro ⟨rfl, rfl⟩ i hi
            rw [← hz₀]; exact mem_image_of_mem e hi
        | line ℓ =>
          simp only [memFam, reduceCtorEq, Elem.line.injEq, false_or, or_false]
          exact ⟨fun hall => huniq ℓ ⟨hall i₁ hi₁, hall i₂ hi₂⟩, fun h i hi => h ▸ hcol i hi⟩
        | bot =>
          simp [memFam]
      · push Not at hpair
        right; right; left
        refine ⟨ℓ₀, hge2, hcol, hpair, ?_⟩
        ext a
        rw [hmem]
        simp only [lineDown, mem_insert, mem_singleton]
        cases a with
        | pt y =>
          simp only [memFam, reduceCtorEq, or_self, iff_false]
          intro hall
          exact hxy ((hall i₁ hi₁).symm.trans (hall i₂ hi₂))
        | pair ℓ z =>
          simp only [memFam, reduceCtorEq, or_self, iff_false]
          intro hall
          have hℓ : ℓ = ℓ₀ :=
            huniq ℓ ⟨pairSet_sub_line cfg ℓ z (hall i₁ hi₁),
              pairSet_sub_line cfg ℓ z (hall i₂ hi₂)⟩
          subst hℓ
          have hsub : I.image e ⊆ cfg.pairSet ℓ z := by
            intro x hx
            obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
            exact hall i hi
          have hcard2 : (I.image e).card = 2 := by
            have hle := card_le_card hsub
            rw [cfg.card_two] at hle
            have hge : 2 ≤ (I.image e).card := by
              rw [card_image_of_injective _ e.injective]; exact hge2
            omega
          exact hpair z (Finset.eq_of_subset_of_card_le hsub (by rw [cfg.card_two, hcard2]))
        | line ℓ =>
          simp only [memFam, Elem.line.injEq, reduceCtorEq, or_false]
          exact ⟨fun hall => huniq ℓ ⟨hall i₁ hi₁, hall i₂ hi₂⟩, fun h i hi => h ▸ hcol i hi⟩
        | bot =>
          simp [memFam]
    · right; right; right
      ext a
      rw [hmem]
      simp only [botDown, mem_singleton]
      cases a with
      | pt y =>
        simp only [memFam, reduceCtorEq, iff_false]
        intro hall; exact hxy ((hall i₁ hi₁).symm.trans (hall i₂ hi₂))
      | pair ℓ z =>
        simp only [memFam, reduceCtorEq, iff_false]
        intro hall
        have hℓ : ℓ = ℓ₀ :=
          huniq ℓ ⟨pairSet_sub_line cfg ℓ z (hall i₁ hi₁),
            pairSet_sub_line cfg ℓ z (hall i₂ hi₂)⟩
        subst hℓ
        exact hcol fun i hi => pairSet_sub_line cfg ℓ z (hall i hi)
      | line ℓ =>
        simp only [memFam, reduceCtorEq, iff_false]
        intro hall
        have hℓ : ℓ = ℓ₀ := huniq ℓ ⟨hall i₁ hi₁, hall i₂ hi₂⟩
        subst hℓ
        exact hcol hall
      | bot =>
        simp [memFam]

lemma alternating_sum_powerset_eq_zero {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.Nonempty) :
    ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card = 0 := by
  obtain ⟨a, ha⟩ := hs
  let s' := s.erase a
  have hs' : s = insert a s' := (insert_erase ha).symm
  have hnot : a ∉ s' := notMem_erase a s
  rw [hs', Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · have h1 : ∀ t ∈ s'.powerset, (-1 : ℤ) ^ (insert a t).card = -((-1 : ℤ) ^ t.card) := by
        intro t ht
        have hat : a ∉ t := fun h => hnot (mem_powerset.mp ht h)
        rw [card_insert_of_notMem hat, pow_succ]; ring
      rw [sum_congr rfl h1, sum_neg_distrib, add_neg_cancel]
    · intro t₁ ht₁ t₂ ht₂ h
      have h1 : a ∉ t₁ := fun hx => hnot (mem_powerset.mp ht₁ hx)
      have h2 : a ∉ t₂ := fun hx => hnot (mem_powerset.mp ht₂ hx)
      rw [← erase_insert h1, ← erase_insert h2, h]
  · rw [Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨u, _, rfl⟩ := mem_image.mp ht2
    exact hnot (mem_powerset.mp ht1 (mem_insert_self a u))

lemma coeff_lineDown_eq_zero {p w : ℕ} [Fact p.Prime] {𝔪 : Marking p w}
    (cfg : PairConfig p w 𝔪) (e : Fin (p * p) ≃ Pt p) (ℓ : Line p) :
    coefficient (famS cfg e) (lineDown ℓ) = 0 := by
  unfold coefficient
  let L : Finset (Fin (p * p)) := (linePts p ℓ).image e.symm
  have hLcard : L.card = p := by
    rw [card_image_of_injective _ e.symm.injective, card_linePts]
  have hLne : L.Nonempty := card_pos.mp (by rw [hLcard]; exact (Fact.out : p.Prime).pos)
  let Pset : Finset (Finset (Fin (p * p))) :=
    Finset.univ.image (fun z : Fin (p - 1) => (cfg.pairSet ℓ z).image e.symm)
  have hPcard : Pset.card = p - 1 := by
    rw [card_image_of_injective]
    · simp
    · intro z₁ z₂ h
      apply cfg.inj ℓ
      have h' := congrArg (Finset.image e) h
      simp only [Finset.image_image, Function.comp_def, Equiv.apply_symm_apply,
        Finset.image_id'] at h'
      exact h'
  have hcond : ∀ I : Finset (Fin (p * p)),
      (I.Nonempty ∧ intersection (famS cfg e) I = lineDown ℓ) ↔
        (I ⊆ L ∧ 2 ≤ I.card ∧ I ∉ Pset) := by
    intro I
    constructor
    · rintro ⟨hIne, hEq⟩
      rcases intersection_classify cfg e hIne with
        ⟨x, _, hpt⟩ | ⟨ℓ', z, _, hpr⟩ | ⟨ℓ', hge2, hcol, hnp, hln⟩ | hbt
      · exfalso
        have : Elem.pt x ∈ lineDown ℓ := by rw [← hEq, hpt]; exact (mem_famPt cfg x _).mpr rfl
        simp [lineDown] at this
      · exfalso
        have : Elem.pair ℓ' z ∈ lineDown ℓ := by rw [← hEq, hpr]; simp [pairDown]
        simp [lineDown] at this
      · have hℓ : ℓ' = ℓ := by
          have : Elem.line ℓ' ∈ lineDown ℓ := by rw [← hEq, hln]; simp [lineDown]
          simp [lineDown] at this; exact this
        subst hℓ
        refine ⟨?_, hge2, ?_⟩
        · intro i hi
          exact mem_image.mpr ⟨e i, mem_filter.mpr ⟨mem_univ _, hcol i hi⟩, e.symm_apply_apply i⟩
        · intro hmem
          obtain ⟨z, _, hz⟩ := mem_image.mp hmem
          apply hnp z
          have h' := congrArg (Finset.image e) hz.symm
          simp only [Finset.image_image, Function.comp_def, Equiv.apply_symm_apply,
            Finset.image_id'] at h'
          exact h'
      · exfalso
        have : Elem.line ℓ ∈ botDown := by rw [← hbt, hEq]; simp [lineDown]
        simp [botDown] at this
    · rintro ⟨hsub, hge2, hnotP⟩
      have hIne : I.Nonempty := card_pos.mp (by omega)
      refine ⟨hIne, ?_⟩
      have hcol : ∀ i ∈ I, onLine p (e i) ℓ := by
        intro i hi
        obtain ⟨x, hx, hxi⟩ := mem_image.mp (hsub hi)
        have : e i = x := by rw [← hxi]; exact e.apply_symm_apply x
        rw [this]; exact (mem_filter.mp hx).2
      rcases intersection_classify cfg e hIne with
        ⟨x, hIx, _⟩ | ⟨ℓ', z, hIp, _⟩ | ⟨ℓ', _, hcol', _, hln⟩ | hbt
      · exfalso; rw [hIx] at hge2; simp at hge2
      · exfalso
        obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
        have h1 : onLine p (e i₁) ℓ' := pairSet_sub_line cfg ℓ' z (by rw [← hIp]; exact mem_image_of_mem e hi₁)
        have h2 : onLine p (e i₂) ℓ' := pairSet_sub_line cfg ℓ' z (by rw [← hIp]; exact mem_image_of_mem e hi₂)
        have hℓ : ℓ' = ℓ := by
          obtain ⟨ℓ₀, _, huniq⟩ := existsUnique_line (fun h => hne (e.injective h))
          exact (huniq ℓ' ⟨h1, h2⟩).trans (huniq ℓ ⟨hcol i₁ hi₁, hcol i₂ hi₂⟩).symm
        subst hℓ
        apply hnotP
        refine mem_image.mpr ⟨z, mem_univ _, ?_⟩
        rw [← hIp, Finset.image_image]
        simp [Function.comp_def]
      · obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
        have hℓ : ℓ' = ℓ := by
          obtain ⟨ℓ₀, _, huniq⟩ := existsUnique_line (fun h => hne (e.injective h))
          exact (huniq ℓ' ⟨hcol' i₁ hi₁, hcol' i₂ hi₂⟩).trans (huniq ℓ ⟨hcol i₁ hi₁, hcol i₂ hi₂⟩).symm
        rw [hln, hℓ]
      · exfalso
        have hmem : Elem.line ℓ ∈ intersection (famS cfg e) I := by
          simp only [intersection, biUnion_famS, mem_filter, mem_allElems, true_and, famS, mem_famPt]
          exact hcol
        rw [hbt] at hmem; simp [botDown] at hmem
  have hsum_restrict :
      ∑ I ∈ (Finset.univ : Finset (Fin (p * p))).powerset,
        (if I.Nonempty ∧ intersection (famS cfg e) I = lineDown ℓ
         then (-1 : ℤ) ^ (I.card + 1) else 0) =
      ∑ I ∈ L.powerset,
        (if 2 ≤ I.card ∧ I ∉ Pset then (-1 : ℤ) ^ (I.card + 1) else 0) := by
    rw [← Finset.sum_subset (Finset.powerset_mono.mpr (subset_univ L))]
    · refine sum_congr rfl fun I hI => ?_
      simp [hcond, mem_powerset.mp hI]
    · intro I _ hnot
      simp [hcond, show ¬ I ⊆ L from fun h => hnot (mem_powerset.mpr h)]
  rw [hsum_restrict]
  let S0 : Finset (Finset (Fin (p * p))) := {∅}
  let S1 : Finset (Finset (Fin (p * p))) := L.powersetCard 1
  have hPsub : Pset ⊆ L.powerset := by
    intro I hI
    obtain ⟨z, _, rfl⟩ := mem_image.mp hI
    rw [mem_powerset]
    intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    exact mem_image_of_mem e.symm (mem_filter.mpr ⟨mem_univ _, pairSet_sub_line cfg ℓ z hx⟩)
  have hPcard2 : ∀ I ∈ Pset, I.card = 2 := by
    intro I hI
    obtain ⟨z, _, rfl⟩ := mem_image.mp hI
    rw [card_image_of_injective _ e.symm.injective, cfg.card_two]
  have hfull : ∑ I ∈ L.powerset, (-1 : ℤ) ^ (I.card + 1) = 0 := by
    have : ∀ I ∈ L.powerset, (-1 : ℤ) ^ (I.card + 1) = -((-1 : ℤ) ^ I.card) :=
      fun I _ => by rw [pow_succ]; ring
    rw [sum_congr rfl this, sum_neg_distrib, alternating_sum_powerset_eq_zero hLne, neg_zero]
  have hsplit :
      ∑ I ∈ L.powerset, (-1 : ℤ) ^ (I.card + 1) =
        (∑ I ∈ L.powerset, if 2 ≤ I.card ∧ I ∉ Pset then (-1 : ℤ) ^ (I.card + 1) else 0) +
        (∑ I ∈ L.powerset, if ¬ (2 ≤ I.card ∧ I ∉ Pset) then (-1 : ℤ) ^ (I.card + 1) else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun I _ => by by_cases h : 2 ≤ I.card ∧ I ∉ Pset <;> simp [h]
  have hrem_eq : L.powerset.filter (fun I => ¬ (2 ≤ I.card ∧ I ∉ Pset)) = S0 ∪ S1 ∪ Pset := by
    ext I
    simp only [mem_filter, mem_powerset, mem_union, S0, S1, mem_singleton, mem_powersetCard]
    constructor
    · rintro ⟨hsub, hnot⟩
      by_cases h0 : I.card = 0
      · left; left; exact card_eq_zero.mp h0
      · by_cases h1 : I.card = 1
        · left; right; exact ⟨hsub, h1⟩
        · right
          have hge2 : 2 ≤ I.card := by omega
          by_contra hnp
          exact hnot ⟨hge2, hnp⟩
    · rintro ((rfl | ⟨hsub, h1⟩) | hP)
      · exact ⟨empty_subset _, by simp⟩
      · exact ⟨hsub, by omega⟩
      · exact ⟨mem_powerset.mp (hPsub hP), fun h => h.2 hP⟩
  have hrem_sum :
      (∑ I ∈ L.powerset, if ¬ (2 ≤ I.card ∧ I ∉ Pset) then (-1 : ℤ) ^ (I.card + 1) else 0) =
        0 := by
    rw [← Finset.sum_filter, hrem_eq]
    have hd1 : Disjoint S0 S1 := by
      rw [disjoint_left]; intro I h1 h2
      rw [mem_singleton.mp h1] at h2; simp [S1] at h2
    have hd2 : Disjoint (S0 ∪ S1) Pset := by
      rw [disjoint_left]; intro I h1 h2
      have h2c := hPcard2 I h2
      rcases mem_union.mp h1 with h0 | h1'
      · rw [mem_singleton.mp h0] at h2c; simp at h2c
      · have := (mem_powersetCard.mp h1').2; omega
    rw [sum_union hd2, sum_union hd1]
    have hs0 : ∑ I ∈ S0, (-1 : ℤ) ^ (I.card + 1) = -1 := by simp [S0]
    have hs1 : ∑ I ∈ S1, (-1 : ℤ) ^ (I.card + 1) = (p : ℤ) := by
      have hcon : ∀ I ∈ S1, (-1 : ℤ) ^ (I.card + 1) = 1 := by
        intro I hI; rw [(mem_powersetCard.mp hI).2]; norm_num
      rw [sum_congr rfl hcon, sum_const, nsmul_eq_mul, mul_one,
        card_powersetCard, hLcard, Nat.choose_one_right]
    have hsP : ∑ I ∈ Pset, (-1 : ℤ) ^ (I.card + 1) = -((p - 1 : ℕ) : ℤ) := by
      have hcon : ∀ I ∈ Pset, (-1 : ℤ) ^ (I.card + 1) = -1 := by
        intro I hI; rw [hPcard2 I hI]; norm_num
      rw [sum_congr rfl hcon, sum_const, nsmul_eq_mul, hPcard]; ring
    rw [hs0, hs1, hsP]
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    omega
  linarith

lemma available_classify {p w : ℕ} [Fact p.Prime] {𝔪 : Marking p w}
    (cfg : PairConfig p w 𝔪) (e : Fin (p * p) ≃ Pt p) {A : Finset (Elem p)}
    (hA : coefficient (famS cfg e) A ≠ 0) :
    (∃ x : Pt p, A = famPt cfg x) ∨
    (∃ (ℓ : Line p) (z : Fin (p - 1)), A = pairDown ℓ z) ∨
    A = botDown := by
  have hex : ∃ I ∈ (Finset.univ : Finset (Fin (p * p))).powerset,
      I.Nonempty ∧ intersection (famS cfg e) I = A := by
    by_contra hall
    push Not at hall
    apply hA
    unfold coefficient
    refine Finset.sum_eq_zero fun I hI => ?_
    rw [if_neg]; rintro ⟨h1, h2⟩; exact hall I hI h1 h2
  obtain ⟨I, _, hIne, hEq⟩ := hex
  rcases intersection_classify cfg e hIne with
    ⟨x, _, hpt⟩ | ⟨ℓ, z, _, hpr⟩ | ⟨ℓ, _, _, _, hln⟩ | hbt
  · left; exact ⟨x, hEq.symm.trans hpt⟩
  · right; left; exact ⟨ℓ, z, hEq.symm.trans hpr⟩
  · exfalso
    have hAeq : A = lineDown ℓ := hEq.symm.trans hln
    rw [hAeq] at hA
    exact hA (coeff_lineDown_eq_zero cfg e ℓ)
  · right; right; exact hEq.symm.trans hbt

/-! ### Part 5: Zeta-basis linear functional and medium-state descent -/

def degMark {p w : ℕ} [NeZero p] {𝔪 : Marking p w} (cfg : PairConfig p w 𝔪)
    (ℓ : Line p) (x : Pt p) : ℤ :=
  ((Finset.univ.filter (fun z : Fin (p - 1) => x ∈ cfg.pairSet ℓ z)).card : ℤ)

def psi {p w : ℕ} [NeZero p] {𝔪 : Marking p w} (cfg : PairConfig p w 𝔪)
    (ℓ : Line p) (X : Finset (Elem p)) : ℤ :=
  (if Elem.line ℓ ∈ X then (1 : ℤ) else 0)
  - ∑ x ∈ linePts p ℓ \ (𝔪 ℓ).1, (if Elem.pt x ∈ X then (1 : ℤ) else 0)
  - ∑ z : Fin (p - 1), (if Elem.pair ℓ z ∈ X then (1 : ℤ) else 0)
  + ∑ x ∈ (𝔪 ℓ).1, (degMark cfg ℓ x - 1) * (if Elem.pt x ∈ X then (1 : ℤ) else 0)

lemma psi_disjointUnion {p w : ℕ} [NeZero p] {𝔪 : Marking p w} (cfg : PairConfig p w 𝔪)
    (ℓ : Line p) {A B : Finset (Elem p)} (hdisj : Disjoint A B) :
    psi cfg ℓ (A ∪ B) = psi cfg ℓ A + psi cfg ℓ B := by
  have hind : ∀ a : Elem p,
      (if a ∈ A ∪ B then (1 : ℤ) else 0) =
        (if a ∈ A then (1 : ℤ) else 0) + (if a ∈ B then (1 : ℤ) else 0) := by
    intro a
    by_cases ha : a ∈ A
    · have hb : a ∉ B := Finset.disjoint_left.mp hdisj ha
      simp [ha, hb]
    · by_cases hb : a ∈ B <;> simp [ha, hb]
  unfold psi
  simp_rw [hind, mul_add, sum_add_distrib]
  ring

lemma psi_sdiff {p w : ℕ} [NeZero p] {𝔪 : Marking p w} (cfg : PairConfig p w 𝔪)
    (ℓ : Line p) {A B : Finset (Elem p)} (hsub : B ⊆ A) :
    psi cfg ℓ (A \ B) = psi cfg ℓ A - psi cfg ℓ B := by
  have hind : ∀ a : Elem p,
      (if a ∈ A \ B then (1 : ℤ) else 0) =
        (if a ∈ A then (1 : ℤ) else 0) - (if a ∈ B then (1 : ℤ) else 0) := by
    intro a
    by_cases hb : a ∈ B
    · have ha : a ∈ A := hsub hb
      simp [ha, hb]
    · by_cases ha : a ∈ A <;> simp [ha, hb]
  unfold psi
  simp_rw [hind, mul_sub, sum_sub_distrib]
  ring

lemma psi_botDown {p w : ℕ} [NeZero p] {𝔪 : Marking p w} (cfg : PairConfig p w 𝔪)
    (ℓ : Line p) : psi cfg ℓ botDown = 0 := by
  simp [psi, botDown]

lemma psi_pairDown {p w : ℕ} [NeZero p] {𝔪 : Marking p w} (cfg : PairConfig p w 𝔪)
    (ℓ ℓ' : Line p) (z' : Fin (p - 1)) : psi cfg ℓ (pairDown ℓ' z') = 0 := by
  unfold psi
  have h1 : ∀ x ∈ linePts p ℓ \ (𝔪 ℓ).1, Elem.pt x ∉ pairDown ℓ' z' := by simp [pairDown]
  have h2 : ∀ x ∈ (𝔪 ℓ).1, Elem.pt x ∉ pairDown ℓ' z' := by simp [pairDown]
  have hs1 : ∑ x ∈ linePts p ℓ \ (𝔪 ℓ).1, (if Elem.pt x ∈ pairDown ℓ' z' then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun x hx => if_neg (h1 x hx)
  have hs2 : ∑ x ∈ (𝔪 ℓ).1, (degMark cfg ℓ x - 1) *
      (if Elem.pt x ∈ pairDown ℓ' z' then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun x hx => by rw [if_neg (h2 x hx), mul_zero]
  rw [hs1, hs2, sub_zero, add_zero]
  by_cases hℓ : ℓ = ℓ'
  · subst hℓ
    have hline : Elem.line ℓ ∈ pairDown ℓ z' := by simp [pairDown]
    have hpair : ∑ z : Fin (p - 1), (if Elem.pair ℓ z ∈ pairDown ℓ z' then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single z']
      · simp [pairDown]
      · intro z _ hne; simp [pairDown, hne]
      · intro h; exact (h (mem_univ z')).elim
    rw [if_pos hline, hpair, sub_self]
  · have hline : Elem.line ℓ ∉ pairDown ℓ' z' := by simp [pairDown, hℓ]
    have hpair : ∑ z : Fin (p - 1), (if Elem.pair ℓ z ∈ pairDown ℓ' z' then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun z _ => by simp [pairDown, hℓ]
    rw [if_neg hline, hpair, sub_self]

lemma psi_famPt {p w : ℕ} [NeZero p] {𝔪 : Marking p w} (cfg : PairConfig p w 𝔪)
    (ℓ : Line p) (x : Pt p) : psi cfg ℓ (famPt cfg x) = 0 := by
  unfold psi
  have hline_iff : Elem.line ℓ ∈ famPt cfg x ↔ onLine p x ℓ := mem_famPt cfg x (Elem.line ℓ)
  have hpt_iff : ∀ y : Pt p, Elem.pt y ∈ famPt cfg x ↔ y = x := fun y => mem_famPt cfg x (Elem.pt y)
  have hpair_iff : ∀ z : Fin (p - 1), Elem.pair ℓ z ∈ famPt cfg x ↔ x ∈ cfg.pairSet ℓ z :=
    fun z => mem_famPt cfg x (Elem.pair ℓ z)
  by_cases hxℓ : onLine p x ℓ
  · have hxl : x ∈ linePts p ℓ := mem_filter.mpr ⟨mem_univ _, hxℓ⟩
    rw [if_pos (hline_iff.mpr hxℓ)]
    by_cases hxm : x ∈ (𝔪 ℓ).1
    · have hnot : x ∉ linePts p ℓ \ (𝔪 ℓ).1 := fun h => (mem_sdiff.mp h).2 hxm
      have hs1 : ∑ y ∈ linePts p ℓ \ (𝔪 ℓ).1,
          (if Elem.pt y ∈ famPt cfg x then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun y hy => if_neg fun h => hnot ((hpt_iff y).mp h ▸ hy)
      have hs2 : ∑ z : Fin (p - 1),
          (if Elem.pair ℓ z ∈ famPt cfg x then (1 : ℤ) else 0) = degMark cfg ℓ x := by
        unfold degMark
        have hEq : (Finset.univ.filter (fun z : Fin (p - 1) => Elem.pair ℓ z ∈ famPt cfg x)) =
            Finset.univ.filter (fun z : Fin (p - 1) => x ∈ cfg.pairSet ℓ z) := by
          ext z; simp [hpair_iff]
        rw [← hEq, Finset.card_filter]; simp
      have hs3 : ∑ y ∈ (𝔪 ℓ).1, (degMark cfg ℓ y - 1) *
          (if Elem.pt y ∈ famPt cfg x then (1 : ℤ) else 0) = degMark cfg ℓ x - 1 := by
        rw [Finset.sum_eq_single x]
        · rw [if_pos ((hpt_iff x).mpr rfl), mul_one]
        · intro y _ hne; rw [if_neg fun h => hne ((hpt_iff y).mp h), mul_zero]
        · intro h; exact (h hxm).elim
      rw [hs1, hs2, hs3]; ring
    · have hin : x ∈ linePts p ℓ \ (𝔪 ℓ).1 := mem_sdiff.mpr ⟨hxl, hxm⟩
      have hs1 : ∑ y ∈ linePts p ℓ \ (𝔪 ℓ).1,
          (if Elem.pt y ∈ famPt cfg x then (1 : ℤ) else 0) = 1 := by
        rw [Finset.sum_eq_single x]
        · exact if_pos ((hpt_iff x).mpr rfl)
        · intro y _ hne; exact if_neg fun h => hne ((hpt_iff y).mp h)
        · intro h; exact (h hin).elim
      have hs2 : ∑ z : Fin (p - 1),
          (if Elem.pair ℓ z ∈ famPt cfg x then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun z _ => if_neg fun h => hxm (cfg.sub_mark ℓ z ((hpair_iff z).mp h))
      have hs3 : ∑ y ∈ (𝔪 ℓ).1, (degMark cfg ℓ y - 1) *
          (if Elem.pt y ∈ famPt cfg x then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun y hy => by
          rw [if_neg fun h => hxm ((hpt_iff y).mp h ▸ hy), mul_zero]
      rw [hs1, hs2, hs3]; ring
  · rw [if_neg fun h => hxℓ (hline_iff.mp h)]
    have hnotl : x ∉ linePts p ℓ := fun h => hxℓ (mem_filter.mp h).2
    have hnotm : x ∉ (𝔪 ℓ).1 := fun h => hnotl ((mem_powersetCard.mp (𝔪 ℓ).2).1 h)
    have hs1 : ∑ y ∈ linePts p ℓ \ (𝔪 ℓ).1,
        (if Elem.pt y ∈ famPt cfg x then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun y hy => if_neg fun h => hnotl ((hpt_iff y).mp h ▸ (mem_sdiff.mp hy).1)
    have hs2 : ∑ z : Fin (p - 1),
        (if Elem.pair ℓ z ∈ famPt cfg x then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun z _ => if_neg fun h => hxℓ (pairSet_sub_line cfg ℓ z ((hpair_iff z).mp h))
    have hs3 : ∑ y ∈ (𝔪 ℓ).1, (degMark cfg ℓ y - 1) *
        (if Elem.pt y ∈ famPt cfg x then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun y hy => by
        rw [if_neg fun h => hnotm ((hpt_iff y).mp h ▸ hy), mul_zero]
    rw [hs1, hs2, hs3]; ring

lemma psi_eq_zero_of_buildable {p w : ℕ} [Fact p.Prime] {𝔪 : Marking p w}
    (cfg : PairConfig p w 𝔪) (e : Fin (p * p) ≃ Pt p) (ℓ : Line p)
    {X : Finset (Elem p)}
    (hX : Buildable (fun A => coefficient (famS cfg e) A ≠ 0) X) :
    psi cfg ℓ X = 0 := by
  induction hX with
  | base hA =>
    rcases available_classify cfg e hA with ⟨x, rfl⟩ | ⟨ℓ', z', rfl⟩ | rfl
    · exact psi_famPt cfg ℓ x
    · exact psi_pairDown cfg ℓ ℓ' z'
    · exact psi_botDown cfg ℓ
  | disjointUnion _ _ hdisj ihA ihB =>
    rw [psi_disjointUnion cfg ℓ hdisj, ihA, ihB, add_zero]
  | subsetComplement _ _ hsub ihA ihB =>
    rw [psi_sdiff cfg ℓ hsub, ihA, ihB, sub_zero]

def ptsOf (p : ℕ) [NeZero p] (X : Finset (Elem p)) : Finset (Pt p) :=
  Finset.univ.filter (fun x => Elem.pt x ∈ X)

lemma admissible_ptsOf_of_buildable {p w : ℕ} [Fact p.Prime] {𝔪 : Marking p w}
    (cfg : PairConfig p w 𝔪) (e : Fin (p * p) ≃ Pt p) {X : Finset (Elem p)}
    (hX : Buildable (fun A => coefficient (famS cfg e) A ≠ 0) X) :
    Admissible 𝔪 (ptsOf p X) := by
  intro ℓ hge2
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hnomark : ∀ x ∈ (𝔪 ℓ).1, Elem.pt x ∉ X := by
    intro x hxm hxX
    have hx : x ∈ ptsOf p X ∩ (𝔪 ℓ).1 :=
      mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxX⟩, hxm⟩
    rw [hemp] at hx; exact notMem_empty x hx
  have hpsi : psi cfg ℓ X = 0 := psi_eq_zero_of_buildable cfg e ℓ hX
  unfold psi at hpsi
  have hm0 : ∑ x ∈ (𝔪 ℓ).1, (degMark cfg ℓ x - 1) * (if Elem.pt x ∈ X then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun x hx => by rw [if_neg (hnomark x hx), mul_zero]
  rw [hm0, add_zero] at hpsi
  have hpair_nn : (0 : ℤ) ≤ ∑ z : Fin (p - 1), (if Elem.pair ℓ z ∈ X then (1 : ℤ) else 0) :=
    Finset.sum_nonneg fun z _ => by split_ifs <;> norm_num
  have hline_le : (if Elem.line ℓ ∈ X then (1 : ℤ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have hunm_le : ∑ x ∈ linePts p ℓ \ (𝔪 ℓ).1, (if Elem.pt x ∈ X then (1 : ℤ) else 0) ≤ 1 := by
    linarith
  have hEq : ptsOf p X ∩ linePts p ℓ = (linePts p ℓ \ (𝔪 ℓ).1).filter (fun x => Elem.pt x ∈ X) := by
    ext x
    simp only [ptsOf, mem_inter, mem_filter, mem_univ, true_and, mem_sdiff]
    constructor
    · rintro ⟨hxX, hxl⟩
      exact ⟨⟨hxl, fun hxm => hnomark x hxm hxX⟩, hxX⟩
    · rintro ⟨⟨hxl, _⟩, hxX⟩
      exact ⟨hxX, hxl⟩
  have hcard_eq : ((ptsOf p X ∩ linePts p ℓ).card : ℤ) =
      ∑ x ∈ linePts p ℓ \ (𝔪 ℓ).1, (if Elem.pt x ∈ X then (1 : ℤ) else 0) := by
    rw [hEq, Finset.card_filter]; simp
  omega

lemma ptsOf_available_card_le_one {p w : ℕ} [Fact p.Prime] {𝔪 : Marking p w}
    (cfg : PairConfig p w 𝔪) (e : Fin (p * p) ≃ Pt p) {A : Finset (Elem p)}
    (hA : coefficient (famS cfg e) A ≠ 0) :
    (ptsOf p A).card ≤ 1 := by
  rcases available_classify cfg e hA with ⟨x, rfl⟩ | ⟨ℓ, z, rfl⟩ | rfl
  · have hEq : ptsOf p (famPt cfg x) = {x} := by
      ext y; simp [ptsOf, mem_famPt, memFam]
    rw [hEq, card_singleton]
  · have hEq : ptsOf p (pairDown ℓ z) = ∅ := by
      ext y; simp [ptsOf, pairDown]
    rw [hEq, card_empty]; omega
  · have hEq : ptsOf p botDown = ∅ := by
      ext y; simp [ptsOf, botDown]
    rw [hEq, card_empty]; omega

lemma exists_medium_of_buildable {p w : ℕ} [Fact p.Prime] {𝔪 : Marking p w}
    (cfg : PairConfig p w 𝔪) (e : Fin (p * p) ≃ Pt p) {X : Finset (Elem p)}
    (hX : Buildable (fun A => coefficient (famS cfg e) A ≠ 0) X)
    (hge : 2 * p ≤ (ptsOf p X).card) :
    ∃ Y : Finset (Elem p),
      Buildable (fun A => coefficient (famS cfg e) A ≠ 0) Y ∧
      2 * p ≤ (ptsOf p Y).card ∧ (ptsOf p Y).card ≤ 4 * p := by
  induction hX with
  | base hA =>
    have hle := ptsOf_available_card_le_one cfg e hA
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  | @disjointUnion A B hA hB hdisj ihA ihB =>
    have hpts : ptsOf p (A ∪ B) = ptsOf p A ∪ ptsOf p B := by
      ext x; simp [ptsOf]
    have hdisj' : Disjoint (ptsOf p A) (ptsOf p B) := by
      rw [disjoint_left]; intro x hxA hxB
      exact Finset.disjoint_left.mp hdisj (mem_filter.mp hxA).2 (mem_filter.mp hxB).2
    have hcard : (ptsOf p (A ∪ B)).card = (ptsOf p A).card + (ptsOf p B).card := by
      rw [hpts, card_union_of_disjoint hdisj']
    by_cases ha : 2 * p ≤ (ptsOf p A).card
    · exact ihA ha
    · by_cases hb : 2 * p ≤ (ptsOf p B).card
      · exact ihB hb
      · exact ⟨A ∪ B, Buildable.disjointUnion hA hB hdisj, hge, by omega⟩
  | @subsetComplement A B hA hB hsub ihA _ =>
    have hpts_sub : ptsOf p (A \ B) ⊆ ptsOf p A := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp (mem_filter.mp hx).2).1⟩
    exact ihA (le_trans hge (card_le_card hpts_sub))

/-! ### Part 6: Universe lifting and final refutation -/

lemma buildable_map_equiv {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {avail : Finset α → Prop} {X : Finset β}
    (hX : Buildable (fun B => avail (B.map e.symm.toEmbedding)) X) :
    Buildable avail (X.map e.symm.toEmbedding) := by
  induction hX with
  | base hA => exact Buildable.base hA
  | disjointUnion _ _ hdisj ihA ihB =>
    rw [Finset.map_union]
    refine Buildable.disjointUnion ihA ihB (Finset.disjoint_left.mpr fun a ha hb => ?_)
    obtain ⟨b₁, hb₁, rfl⟩ := mem_map.mp ha
    obtain ⟨b₂, hb₂, heq⟩ := mem_map.mp hb
    have : b₁ = b₂ := e.symm.injective heq.symm
    exact Finset.disjoint_left.mp hdisj hb₁ (this ▸ hb₂)
  | subsetComplement _ _ hsub ihA ihB =>
    rw [Finset.map_sdiff]
    exact Buildable.subsetComplement ihA ihB (Finset.map_subset_map.mpr hsub)

lemma coeff_map_equiv {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β] {n : ℕ}
    (e : α ≃ β) (S : Fin n → Finset α) (B : Finset β) :
    coefficient (fun i => (S i).map e.toEmbedding) B =
      coefficient S (B.map e.symm.toEmbedding) := by
  unfold coefficient
  refine sum_congr rfl fun I _ => ?_
  have hinter : (intersection (fun i => (S i).map e.toEmbedding) I).map e.symm.toEmbedding =
      intersection S I := by
    ext a
    simp only [intersection, mem_map, Equiv.toEmbedding_apply, mem_filter, mem_biUnion, mem_univ,
      true_and]
    constructor
    · rintro ⟨b, ⟨⟨j, ⟨a', ha', rfl⟩⟩, hall⟩, rfl⟩
      simp only [Equiv.symm_apply_apply]
      refine ⟨⟨j, ha'⟩, fun i hi => ?_⟩
      obtain ⟨a'', ha'', heq⟩ := hall i hi
      rwa [e.injective heq] at ha''
    · rintro ⟨⟨j, hj⟩, hall⟩
      refine ⟨e a, ⟨⟨j, ⟨a, hj, rfl⟩⟩, fun i hi => ⟨a, hall i hi, rfl⟩⟩, e.symm_apply_apply a⟩
  have hiff : intersection (fun i => (S i).map e.toEmbedding) I = B ↔
      intersection S I = B.map e.symm.toEmbedding := by
    constructor
    · intro h; rw [← h, hinter]
    · intro h
      have h' := congrArg (Finset.map e.toEmbedding) h
      rw [← hinter, Finset.map_map, Finset.map_map] at h'
      simpa using h'
  simp [hiff]

universe u

lemma not_main : ¬ (type_of% @OMA.S_mo_467258.main.{u}) := by
  intro hmain
  obtain ⟨p, hp108, hpPrime⟩ := Nat.exists_infinite_primes (10 ^ 8)
  have : Fact p.Prime := ⟨hpPrime⟩
  let w := Nat.sqrt (2 * p) + 2
  obtain ⟨𝔪, h𝔪⟩ := exists_good_marking (p := p) hp108
  have hchoose : p - 1 ≤ w.choose 2 := by
    have hlt : 2 * p < (Nat.sqrt (2 * p) + 1) * (Nat.sqrt (2 * p) + 1) :=
      Nat.lt_succ_sqrt (2 * p)
    have hp2 : (p - 1) * 2 ≤ 2 * p := by omega
    have hw1 : w - 1 = Nat.sqrt (2 * p) + 1 := by dsimp only [w]; omega
    have h1 : (p - 1) * 2 ≤ w * (w - 1) := by dsimp only [w]; rw [hw1]; nlinarith
    rw [Nat.choose_two_right]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
  obtain ⟨cfg⟩ := exists_pairConfig 𝔪 hchoose
  have hcardPt : Fintype.card (Pt p) = p * p := by
    rw [Fintype.card_prod, ZMod.card]
  let e : Fin (p * p) ≃ Pt p := (Fintype.equivFinOfCardEq hcardPt).symm
  let eLift : Elem p ≃ ULift.{u} (Elem p) := Equiv.ulift.symm
  let SLift : Fin (p * p) → Finset (ULift.{u} (Elem p)) :=
    fun i => (famS cfg e i).map eLift.toEmbedding
  have hn : 0 < p * p := by positivity
  have hanti : ∀ i j, i ≠ j → ¬ SLift i ⊆ SLift j := by
    intro i j hij hsub
    exact famS_antichain cfg e i j hij (Finset.map_subset_map.mp hsub)
  have hbuildLift :
      Buildable (fun B => coefficient SLift B ≠ 0) (Finset.univ.biUnion SLift) :=
    hmain (ULift.{u} (Elem p)) (p * p) hn SLift hanti
  have hbuildLift' :
      Buildable (fun B => coefficient (famS cfg e) (B.map eLift.symm.toEmbedding) ≠ 0)
        (Finset.univ.biUnion SLift) := by
    have hfun : (fun B => coefficient SLift B ≠ 0) =
        (fun B => coefficient (famS cfg e) (B.map eLift.symm.toEmbedding) ≠ 0) := by
      funext B
      exact propext (by rw [coeff_map_equiv eLift (famS cfg e) B])
    rwa [← hfun]
  have hbuild0 :
      Buildable (fun A => coefficient (famS cfg e) A ≠ 0)
        ((Finset.univ.biUnion SLift).map eLift.symm.toEmbedding) :=
    buildable_map_equiv eLift hbuildLift'
  have hUeq : (Finset.univ.biUnion SLift).map eLift.symm.toEmbedding = allElems p := by
    rw [← biUnion_famS cfg e]
    ext a
    simp only [SLift, mem_map, Equiv.toEmbedding_apply, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨b, ⟨i, a', ha', rfl⟩, rfl⟩
      simpa using ⟨i, ha'⟩
    · rintro ⟨i, ha⟩
      exact ⟨eLift a, ⟨i, a, ha, rfl⟩, eLift.symm_apply_apply a⟩
  rw [hUeq] at hbuild0
  have hall_pts : (ptsOf p (allElems p)).card = p * p := by
    have : ptsOf p (allElems p) = Finset.univ := by
      ext x; simp [ptsOf, mem_allElems]
    rw [this, card_univ, Fintype.card_prod, ZMod.card]
  have hge2p : 2 * p ≤ (ptsOf p (allElems p)).card := by
    rw [hall_pts]; nlinarith
  obtain ⟨Y, hYbuild, hYlo, hYhi⟩ := exists_medium_of_buildable cfg e hbuild0 hge2p
  exact h𝔪 (ptsOf p Y) hYlo hYhi (admissible_ptsOf_of_buildable cfg e hYbuild)

end OMA.P467258

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_467258.main) :=
  OMA.P467258.not_main
