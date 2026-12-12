import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_6
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Pollington-de Mathan theorem for lacunary sequences

A uniformly lacunary tail bounds the frequency count in each dyadic band. Small integer
neighbourhoods eliminate only a bounded fraction of subintervals at each Cantor stage,
yielding a Holder bijection onto `[0, 1]` of exponent arbitrarily close to `1`.
-/

namespace LI

open Finset Filter Metric
open scoped BigOperators ENNReal NNReal Topology

noncomputable def fr_ (m : ℕ → ℕ) (a b : ℕ) : Finset ℕ := by
  classical
  exact (Ico a b).filter (· ∈ Set.range m)

lemma m_fr {m : ℕ → ℕ} {a b y : ℕ} :
    y ∈ fr_ m a b ↔ a ≤ y ∧ y < b ∧ y ∈ Set.range m := by
  classical
  simp [fr_, and_assoc]

lemma fr_u (m : ℕ → ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    fr_ m a c = fr_ m a b ∪ fr_ m b c := by
  ext y; simp only [mem_union, m_fr]
  by_cases hy : y < b
  · exact ⟨fun h => Or.inl ⟨h.1, hy, h.2.2⟩, by rintro (h | h); exacts [⟨h.1, hy.trans_le hbc, h.2.2⟩, (hy.not_ge h.1).elim]⟩
  · exact ⟨fun h => Or.inr ⟨le_of_not_gt hy, h.2⟩, by rintro (h | h); exacts [(hy h.2.1).elim, ⟨hab.trans h.1, h.2⟩]⟩

lemma fr_d (m : ℕ → ℕ) (a b c : ℕ) : Disjoint (fr_ m a b) (fr_ m b c) :=
  disjoint_left.mpr fun _ h₁ h₂ => (m_fr.mp h₁).2.1.not_ge (m_fr.mp h₂).1

lemma lb_c (m : ℕ → ℕ) (hm : ∀ n, 0 < m n) (hlac : IsLacunary m) :
    ∃ K > 0, ∀ p > 0, (fr_ m p (2 * p)).card ≤ K := by
  classical
  obtain ⟨c, hc, h⟩ := hlac
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hstep (i : ℕ) (hi : N ≤ i) : m i + 1 ≤ m (i + 1) := by
    have h₁ : (0 : ℝ) < m i := by exact_mod_cast hm i
    exact_mod_cast (lt_mul_of_one_lt_left h₁ hc).trans (hN i hi)
  have hplus (i : ℕ) (hi : N ≤ i) (r : ℕ) : m i + r ≤ m (i + r) := by
    induction r with
    | zero => simp
    | succ r ih => simpa only [Nat.add_succ] using (Nat.succ_le_succ ih).trans (hstep (i + r) (by omega))
  have hgrowth (i : ℕ) (hi : N ≤ i) (r : ℕ) : c ^ r * (m i : ℝ) ≤ m (i + r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', mul_assoc, Nat.add_succ]
      exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans (hN (i + r) (by omega)).le
  obtain ⟨J, hJ⟩ := (tendsto_pow_atTop_atTop_of_one_lt hc).eventually_ge_atTop (2 : ℝ) |>.exists
  refine ⟨N + J + 1, by omega, fun p hp => ?_⟩
  let T := (Ico N (N + 2 * p)).filter (fun i => m i ∈ Ico p (2 * p))
  have hTcard : T.card ≤ J := by
    by_cases ht : T.Nonempty
    · let i := T.min' ht
      have hi := mem_filter.mp (min'_mem T ht)
      have hip : p ≤ m i := (mem_Ico.mp hi.2).1
      have hiN : N ≤ i := (mem_Ico.mp hi.1).1
      have hsub : T ⊆ Ico i (i + J) := fun j hj => mem_Ico.mpr ⟨min'_le T j hj, by
        by_contra! hh
        have hjp : m j < 2 * p := (mem_Ico.mp (mem_filter.mp hj).2).2
        have h₂ : (2 : ℝ) * p ≤ c ^ J * m i := by gcongr
        have hgap := hplus (i + J) (by omega) (j - (i + J))
        rw [Nat.add_sub_of_le hh] at hgap
        have hfinal : (2 * p : ℝ) ≤ m j :=
          (h₂.trans (hgrowth i hiN J)).trans (by exact_mod_cast show m (i + J) ≤ m j by omega)
        exact (not_le_of_gt (by exact_mod_cast hjp : (m j : ℝ) < 2 * p)) hfinal⟩
      exact (card_le_card hsub).trans (by simp)
    · simp [not_nonempty_iff_eq_empty.mp ht]
  have hcover : fr_ m p (2 * p) ⊆ ((range N).image m) ∪ (T.image m) := by
    intro y hy
    obtain ⟨hlo, hhi, i, rfl⟩ := m_fr.mp hy
    apply mem_union.mpr
    by_cases hi : i < N
    · exact Or.inl (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩)
    · have hp' := hplus N le_rfl (i - N)
      rw [Nat.add_sub_of_le (le_of_not_gt hi)] at hp'
      exact Or.inr (mem_image.mpr ⟨i, mem_filter.mpr
        ⟨mem_Ico.mpr ⟨le_of_not_gt hi, by omega⟩, mem_Ico.mpr ⟨hlo, hhi⟩⟩, rfl⟩)
  calc _ ≤ (((range N).image m) ∪ (T.image m)).card := card_le_card hcover
    _ ≤ ((range N).image m).card + (T.image m).card := card_union_le _ _
    _ ≤ (range N).card + T.card := Nat.add_le_add card_image_le card_image_le
    _ ≤ _ := by rw [card_range]; omega

lemma band_bounds (m : ℕ → ℕ) {K : ℕ} (hK : ∀ p > 0, (fr_ m p (2 * p)).card ≤ K) (e j : ℕ) :
    (fr_ m (2 ^ e) (2 ^ (e + j))).card ≤ j * K ∧
    (∑ y ∈ fr_ m (2 ^ e) (2 ^ (e + j)), y) + 2 * K * (2 ^ e) ≤ 2 * K * (2 ^ (e + j)) := by
  induction j with
  | zero => simp [fr_]
  | succ j ih =>
    let p := (2 : ℕ) ^ (e + j)
    have hsucc : (2 : ℕ) ^ (e + j.succ) = 2 * p := by dsimp [p]; rw [Nat.add_succ, pow_succ']
    have hep : 0 < p := by dsimp [p]; positivity
    have hcard := hK p hep
    have hsum : (∑ y ∈ fr_ m p (2 * p), y) ≤ K * (2 * p) :=
      ((sum_le_sum fun _ hy => (m_fr.mp hy).2.1.le).trans_eq
        (by rw [sum_const, smul_eq_mul])).trans (Nat.mul_le_mul_right _ hcard)
    rw [hsucc, fr_u m (pow_le_pow_right₀ (by decide) (Nat.le_add_right _ _)) (Nat.le_mul_of_pos_left p (by decide))]
    have hdis := fr_d m (2 ^ e) p (2 * p)
    refine ⟨?_, ?_⟩
    · rw [card_union_of_disjoint hdis, Nat.succ_mul j K]; exact Nat.add_le_add ih.1 hcard
    · rw [sum_union hdis]; dsimp only [p] at *; linarith [ih.2, hsum]

noncomputable def iW (u v : ℝ) : Finset ℤ := Icc ⌈u⌉ ⌊v⌋

lemma m_iw {u v : ℝ} {z : ℤ} : z ∈ iW u v ↔ u ≤ z ∧ (z : ℝ) ≤ v := by
  simp [iW, Int.ceil_le, Int.le_floor]

lemma iw_c {u v : ℝ} (huv : u ≤ v) : ((iW u v).card : ℝ) ≤ v - u + 1 := by
  by_cases h : ⌈u⌉ ≤ ⌊v⌋ + 1
  · have hreal : ((iW u v).card : ℝ) = (⌊v⌋ : ℤ) + 1 - (⌈u⌉ : ℤ) := by
      exact_mod_cast Int.card_Icc_of_le _ _ h
    linarith [Int.floor_le v, Int.le_ceil u]
  · have he : iW u v = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hz => by
      have := Finset.mem_Icc.mp hz; omega
    simp only [he, card_empty, Nat.cast_zero]; linarith

lemma card_nat_window {u v : ℝ} (huv : u ≤ v) (T : Finset ℕ)
    (hT : ∀ i ∈ T, u ≤ (i : ℝ) ∧ (i : ℝ) ≤ v) : (T.card : ℝ) ≤ v - u + 1 :=
  (Nat.cast_le.mpr (card_le_card_of_injOn (fun i : ℕ => (i : ℤ))
    (fun i hi => m_iw.mpr (by simpa only [Int.cast_natCast] using hT i hi))
    (fun _ _ _ _ h => Int.ofNat.inj h))).trans (iw_c huv)

lemma choose_spaced {b : ℕ} {G : Finset ℕ} (h : 2 * b ≤ G.card) :
    ∃ f : Fin b → ℕ, (∀ i, f i ∈ G) ∧ ∀ i j, i ≠ j → f i + 2 ≤ f j ∨ f j + 2 ≤ f i := by
  classical
  let A := G.filter fun i => i % 2 = 0
  let B := G.filter fun i => ¬ i % 2 = 0
  have hsplit : A.card + B.card = G.card := card_filter_add_card_filter_not _
  obtain ⟨P, hPG, hp, hpar⟩ : ∃ P ⊆ G, b ≤ P.card ∧ ∀ i ∈ P, ∀ j ∈ P, i % 2 = j % 2 := by
    by_cases hA : b ≤ A.card
    · exact ⟨A, filter_subset _ _, hA, fun _ hi _ hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm⟩
    · refine ⟨B, filter_subset _ _, by omega, fun i hi j hj => ?_⟩
      have hi' := (mem_filter.mp hi).2; have hj' := (mem_filter.mp hj).2; omega
  obtain ⟨T, hTP, hT⟩ := exists_subset_card_eq hp
  let f : Fin b → ℕ := fun i => T.orderEmbOfFin hT i
  refine ⟨f, fun i => hPG (hTP (T.orderEmbOfFin_mem hT i)), fun i j hij => ?_⟩
  have hne : f i ≠ f j := fun hv => hij ((T.orderEmbOfFin hT).injective (by dsimp only [f] at hv; exact hv))
  have hmod := hpar _ (hTP (T.orderEmbOfFin_mem hT i)) _ (hTP (T.orderEmbOfFin_mem hT j))
  dsimp only [f] at hne ⊢
  change T.orderEmbOfFin hT i + 2 ≤ T.orderEmbOfFin hT j ∨ T.orderEmbOfFin hT j + 2 ≤ T.orderEmbOfFin hT i
  omega

lemma choose_children (b : ℕ) (hb : 0 < b) (F : Finset ℕ) (a l ε : ℝ)
    (hl : 0 < l) (he : 0 < ε) (hehalf : ε ≤ 1 / 2) (hm : ∀ m ∈ F, 0 < m ∧ 2 * ε ≤ (m : ℝ) * l)
    (hcount : 3 * ((4 * (b : ℝ) * l) * (∑ m ∈ F, (m : ℝ)) + 2 * F.card) ≤ 2 * (b : ℝ)) :
    ∃ f : Fin b → ℕ, (∀ i, f i < 4 * b) ∧
      (∀ i j, i ≠ j → f i + 2 ≤ f j ∨ f j + 2 ≤ f i) ∧
      ∀ i (x : ℝ), x ∈ Set.Icc (a + f i * l) (a + (f i + 1) * l) →
        ∀ m ∈ F, ∀ z : ℤ, ε < |x * (m : ℝ) - z| := by
  classical
  let Q := 4 * b
  let pL := (Q : ℝ) * l
  have hPL : 0 < pL := mul_pos (by exact_mod_cast Nat.mul_pos (by decide) hb) hl
  let Z (m : ℕ) := iW (m * a - ε) (m * (a + pL) + ε)
  let cut (m : ℕ) (z : ℤ) : Finset ℕ := (range Q).filter fun i =>
    m * (a + (i : ℝ) * l) - ε ≤ z ∧ (z : ℝ) ≤ m * (a + ((i : ℝ) + 1) * l) + ε
  let bad := F.biUnion fun m => (Z m).biUnion (cut m)
  have hZ (m : ℕ) : ((Z m).card : ℝ) ≤ m * pL + 2 := by
    have := mul_nonneg (Nat.cast_nonneg m) hPL.le
    exact (iw_c (u := m * a - ε) (v := m * (a + pL) + ε) (by linarith)).trans (by linarith)
  have hcut (m : ℕ) (hmF : m ∈ F) (z : ℤ) : (cut m z).card ≤ 3 := by
    obtain ⟨_, hm_len⟩ := hm m hmF
    have hml : 0 < (m : ℝ) * l := by positivity
    let u := ((z : ℝ) - ε - m * a) / (m * l)
    let v := ((z : ℝ) + ε - m * a) / (m * l)
    have hvu : v - u = (2 * ε) / ((m : ℝ) * l) := by dsimp [u, v]; ring
    have hx := card_nat_window (u := u - 1) (v := v) (by linarith [div_nonneg (by linarith : 0 ≤ 2 * ε) hml.le])
      (cut m z) fun i hi' => by
        obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hi'
        exact ⟨by rw [sub_le_iff_le_add, div_le_iff₀ hml]; nlinarith only [h₂],
          by rw [le_div_iff₀ hml]; nlinarith only [h₁]⟩
    have : ((cut m z).card : ℝ) ≤ 3 := by
      have hfrac : (2 * ε) / ((m : ℝ) * l) ≤ 1 := (div_le_one hml).mpr hm_len
      linarith
    exact_mod_cast this
  have hbSub : bad ⊆ range Q := fun _ hi =>
    Exists.elim (mem_biUnion.mp hi) fun _ h => Exists.elim (mem_biUnion.mp h.2) fun _ hz => (mem_filter.mp hz.2).1
  have bad_bound : (bad.card : ℝ) ≤ (2 : ℝ) * b := calc
    (bad.card : ℝ) ≤ ((∑ m ∈ F, 3 * (Z m).card : ℕ) : ℝ) := Nat.cast_le.mpr
        (card_biUnion_le.trans (sum_le_sum fun m hmF => card_biUnion_le.trans
          ((sum_le_sum fun z _ => hcut m hmF z).trans_eq (by rw [sum_const, smul_eq_mul, mul_comm]))))
    _ ≤ ∑ m ∈ F, (3 : ℝ) * (m * pL + 2) := by
        push_cast; exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hZ m) (by norm_num)
    _ = 3 * (pL * (∑ m ∈ F, (m : ℝ)) + 2 * F.card) := by
        simp only [← mul_sum, sum_add_distrib, sum_const, ← sum_mul]; ring
    _ ≤ _ := by simpa [pL, Q] using hcount
  let G := range Q \ bad
  have hg : 2 * b ≤ G.card := by
    have bad_card_nat : bad.card ≤ 2 * b :=
      by exact_mod_cast (by simpa using bad_bound : ((bad.card : ℕ) : ℝ) ≤ ((2 * b : ℕ) : ℝ))
    rw [show G = range Q \ bad from rfl, card_sdiff_of_subset hbSub, card_range]; dsimp [Q]; omega
  obtain ⟨f, hf, hspace⟩ := choose_spaced hg
  have hfR (i : Fin b) : f i < Q := mem_range.mp (mem_sdiff.mp (hf i)).1
  refine ⟨f, hfR, hspace, fun i x hx m hmF z => by
    by_contra! hz
    obtain ⟨hzl, hzh⟩ := abs_le.mp hz
    have hiQ : ((f i : ℝ) + 1) ≤ Q := by exact_mod_cast Nat.succ_le_of_lt (hfR i)
    have ha : a ≤ x := (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hl.le)).trans hx.1
    have hxQ : x ≤ a + pL := by
      dsimp only [pL]; exact hx.2.trans (add_le_add_right (mul_le_mul_of_nonneg_right hiQ hl.le) a)
    have h0 := Nat.cast_nonneg (α := ℝ) m
    exact (mem_sdiff.mp (hf i)).2 (mem_biUnion.mpr ⟨m, hmF, mem_biUnion.mpr ⟨z, m_iw.mpr
      ⟨by nlinarith only [hzh, h0, ha], by nlinarith only [hzl, h0, hxQ]⟩,
      mem_filter.mpr ⟨mem_range.mpr (hfR i), by nlinarith only [hzh, h0, hx.1], by nlinarith only [hzl, h0, hx.2]⟩⟩⟩)⟩

abbrev UI := Set.Icc (0 : ℝ) 1

noncomputable def width (q : ℕ) (c : ℝ) (n : ℕ) : ℝ := c / (q : ℝ) ^ n

lemma w_p {q : ℕ} {c : ℝ} (hq : 0 < q) (hc : 0 < c) (n : ℕ) : 0 < width q c n :=
  div_pos hc (pow_pos (by exact_mod_cast hq) _)

lemma width_succ {q : ℕ} (hq : 0 < q) (c : ℝ) (n : ℕ) :
    (q : ℝ) * width q c (n + 1) = width q c n := by
  unfold width; rw [pow_succ', ← mul_div_assoc, mul_div_mul_left _ _ (by exact_mod_cast hq.ne')]

lemma ex_d {b : ℕ} (hb : 1 < b) (x : UI) :
    ∃ d : Fin b, 0 ≤ (b : ℝ) * x - (d : ℕ) ∧ (b : ℝ) * x - (d : ℕ) ≤ 1 := by
  have hx := x.property
  have hb' : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  by_cases hlt : (x : ℝ) < 1
  · let d := ⌊(b : ℝ) * x⌋₊
    refine ⟨⟨d, Nat.floor_lt (mul_nonneg hb'.le hx.1) |>.mpr (by simpa using mul_lt_mul_of_pos_left hlt hb')⟩,
      sub_nonneg.mpr (Nat.floor_le (mul_nonneg hb'.le hx.1)), ?_⟩
    change (b : ℝ) * x - (d : ℝ) ≤ 1
    linarith only [Nat.lt_floor_add_one ((b : ℝ) * x)]
  · have hxeq : (x : ℝ) = 1 := le_antisymm hx.2 (le_of_not_gt hlt)
    refine ⟨⟨b - 1, by omega⟩, ?_, ?_⟩ <;>
      · dsimp; rw [hxeq, mul_one, Nat.cast_sub (by omega), Nat.cast_one]; norm_num

lemma fd_ch {q b : ℕ} (hb : 1 < b) (hq : 0 < q)
    {c : ℝ} (hc : 0 < c) {r : ℝ≥0} (hr : 0 < r) (hbr : (q : ℝ) ^ (r : ℝ) = b)
    (child : ℕ → ℝ → Fin b → ℕ) (hchild : ∀ n a i, child n a i < q)
    (hspace : ∀ n a i j, i ≠ j → child n a i + 2 ≤ child n a j ∨ child n a j + 2 ≤ child n a i)
    {X : Set ℝ} (hX : ∀ l : ℕ → ℝ,
      (∀ n, ∃ i : Fin b, l (n + 1) = l n + (child n (l n) i : ℝ) * width q c (n + 1)) →
      (∀ n, l n ≤ sSup (Set.range l) ∧ sSup (Set.range l) ≤ l n + width q c n) →
      sSup (Set.range l) ∈ X) :
    (r : ℝ≥0∞) ≤ dimH X := by
  classical
  have hbp : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  let d (y : UI) : Fin b := (ex_d hb y).choose
  let next (y : UI) : UI := ⟨(b : ℝ) * y - (d y : ℕ), (ex_d hb y).choose_spec⟩
  let res (y : UI) (n : ℕ) : UI := Nat.rec y (fun _ u => next u) n
  let dg (y : UI) (n : ℕ) : Fin b := d (res y n)
  let left (y : UI) (n : ℕ) : ℝ :=
    Nat.rec 0 (fun k l => l + (child k l (dg y k) : ℝ) * width q c (k + 1)) n
  have hres (y : UI) (n : ℕ) :
      (res y (n + 1)).val = (b : ℝ) * (res y n).val - ((dg y n : ℕ) : ℝ) := rfl
  have hlf (y : UI) (n : ℕ) :
      left y (n + 1) = left y n + (child n (left y n) (dg y n) : ℝ) * width q c (n + 1) := rfl
  have hw (k : ℕ) := (w_p hq hc k).le
  have hmono (y : UI) : Monotone (left y) := monotone_nat_of_le_succ fun n => by
    rw [hlf]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hw _))
  have hanti (y : UI) : Antitone (fun n => left y n + width q c n) := antitone_nat_of_succ_le fun n => by
    have hq' : ((child n (left y n) (dg y n) : ℝ) + 1) ≤ q :=
      by exact_mod_cast Nat.succ_le_of_lt (hchild n _ _)
    rw [hlf, ← width_succ hq c n]
    linarith only [mul_le_mul_of_nonneg_right hq' (hw (n + 1))]
  let φ (y : UI) : ℝ := sSup (Set.range (left y))
  have hpt (y : UI) (n : ℕ) : left y n ≤ φ y ∧ φ y ≤ left y n + width q c n := by
    have hbound (k : ℕ) : ∀ x ∈ Set.range (left y), x ≤ left y k + width q c k := by
      rintro _ ⟨m, rfl⟩
      rcases le_total m k with h | h
      · exact (hmono y h).trans (le_add_of_nonneg_right (hw _))
      · exact (le_add_of_nonneg_right (hw m)).trans (hanti y h)
    exact ⟨le_csSup ⟨_, hbound 0⟩ (Set.mem_range_self n), csSup_le (Set.range_nonempty _) (hbound n)⟩
  have hpr {u v : UI} (n : ℕ) (h : ∀ j < n, dg u j = dg v j) :
      left u n = left v n ∧ (res u n).val - (res v n).val = (b : ℝ) ^ n * ((u : ℝ) - v) := by
    induction n with
    | zero => simp [left, res]
    | succ n ih =>
      obtain ⟨h₁, h₂⟩ := ih fun j hj => h j (hj.trans (Nat.lt_succ_self n))
      have hs := h n (Nat.lt_succ_self n)
      refine ⟨by rw [hlf, hlf, h₁, hs], ?_⟩
      rw [hres, hres, hs, pow_succ']; linarith only [congrArg ((b : ℝ) * ·) h₂]
  have hclose {u v : UI} (n : ℕ) (h : ∀ j < n, dg u j = dg v j) :
      |(u : ℝ) - v| ≤ 1 / (b : ℝ) ^ n := by
    have hbprod : 0 < (b : ℝ) ^ n := pow_pos hbp _
    apply (le_div_iff₀ hbprod).mpr
    rw [mul_comm, ← abs_of_nonneg hbprod.le, ← abs_mul, ← (hpr n h).2]
    exact abs_sub_le_iff.mpr ⟨by linarith [(res u n).property.2, (res v n).property.1],
      by linarith [(res v n).property.2, (res u n).property.1]⟩
  have hsp {u v : UI} (n : ℕ) (hpre : ∀ j < n, dg u j = dg v j)
      (hne : dg u n ≠ dg v n) : width q c (n + 1) ≤ |φ u - φ v| := by
    have hbase := (hpr n hpre).1
    have hu := hpt u (n + 1); have hv := hpt v (n + 1)
    rw [hlf, hbase] at hu; rw [hlf] at hv
    rcases hspace n (left v n) _ _ hne with h | h
    · have hg := mul_le_mul_of_nonneg_right (by exact_mod_cast h :
        (child n (left v n) (dg u n) : ℝ) + 2 ≤ child n (left v n) (dg v n)) (hw (n + 1))
      rw [abs_of_nonpos (by linarith only [hu.2, hv.1, hg, hw (n + 1)])]
      linarith only [hu.2, hv.1, hg]
    · have hg := mul_le_mul_of_nonneg_right (by exact_mod_cast h :
        (child n (left v n) (dg v n) : ℝ) + 2 ≤ child n (left v n) (dg u n)) (hw (n + 1))
      rw [abs_of_nonneg (by linarith only [hv.2, hu.1, hg, hw (n + 1)])]
      linarith only [hv.2, hu.1, hg]
  have hexists (u v : UI) (h : u ≠ v) : ∃ n, dg u n ≠ dg v n := by
    by_contra! he
    have hlim : Tendsto (fun n : ℕ => 1 / (b : ℝ) ^ n) atTop (𝓝 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hb))
    have hle : |(u : ℝ) - v| ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun n => hclose n fun j _ => he j)
    exact h (Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp (hle.antisymm (abs_nonneg _)))))
  have hrate (n : ℕ) : (b : ℝ) / c ^ (r : ℝ) * (width q c (n + 1)) ^ (r : ℝ) = 1 / (b : ℝ) ^ n := by
    have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
    unfold width
    rw [Real.div_rpow hc.le (by positivity), ← Real.rpow_natCast_mul hqreal.le,
      mul_comm ((n + 1 : ℕ) : ℝ), Real.rpow_mul hqreal.le, hbr, Real.rpow_natCast, pow_succ]
    field_simp [(Real.rpow_pos_of_pos hc _).ne', (pow_pos hbp _).ne', hbp.ne']
  let C : ℝ≥0 := ⟨(b : ℝ) / c ^ (r : ℝ), by positivity⟩
  have hbound (u v : UI) : |(u : ℝ) - v| ≤ (C : ℝ) * |φ u - φ v| ^ (r : ℝ) := by
    by_cases heq : u = v
    · simp only [heq, sub_self, abs_zero]; positivity
    · have H := hexists u v heq
      let n := Nat.find H
      calc _ ≤ 1 / (b : ℝ) ^ n := hclose n fun j hj => not_not.mp (Nat.find_min H hj)
        _ = (C : ℝ) * (width q c (n + 1)) ^ (r : ℝ) := (hrate n).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hw _)
          (hsp n (fun j hj => not_not.mp (Nat.find_min H hj)) (Nat.find_spec H)) r.coe_nonneg) C.coe_nonneg
  have hφinj : Function.Injective φ := fun u v h => by
    have hb0 := hbound u v
    rw [h, sub_self, abs_zero, Real.zero_rpow (NNReal.coe_ne_zero.mpr hr.ne'), mul_zero] at hb0
    exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp (hb0.antisymm (abs_nonneg _))))
  let : Nonempty UI := ⟨⟨0, by simp⟩⟩
  let inv (x : ℝ) : ℝ := ((Function.invFun φ x : UI) : ℝ)
  have hinv (y : UI) : inv (φ y) = y := by unfold inv; rw [Function.leftInverse_invFun hφinj y]
  have hhold : HolderOnWith C r inv (Set.range φ) := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    rw [hinv, hinv, edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ r.coe_nonneg,
      ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact NNReal.coe_le_coe.mp (by simpa only [NNReal.coe_mul, NNReal.coe_rpow, ← dist_nndist, Real.dist_eq] using hbound u v)
  have hdim : dimH UI = 1 := by
    rw [Real.dimH_of_nonempty_interior]
    · simp
    · rw [interior_Icc]; exact Set.nonempty_Ioo.mpr zero_lt_one
  have htop : (1 : ℝ≥0∞) ≤ dimH (Set.range φ) / (r : ℝ≥0∞) :=
    hdim ▸ (dimH_mono (by intro y hy; exact ⟨φ ⟨y, hy⟩, Set.mem_range_self _, hinv ⟨y, hy⟩⟩)).trans (hhold.dimH_image_le hr)
  have hbnd : (r : ℝ≥0∞) ≤ dimH (Set.range φ) := by
    simpa only [one_mul] using (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hr.ne'))
      (Or.inl ENNReal.coe_ne_top)).mp htop
  exact hbnd.trans (dimH_mono fun _ ⟨u, hu⟩ => hu ▸ hX (left u) (fun n => ⟨dg u n, hlf u n⟩) (hpt u))

lemma sq_le_two_pow (j : ℕ) (hj : 4 ≤ j) : j ^ 2 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    calc (j + 1) ^ 2 ≤ j ^ 2 + 4 * j := by nlinarith
      _ ≤ j ^ 2 + j * j := Nat.add_le_add_left (Nat.mul_le_mul_right j hj) _
      _ ≤ 2 * 2 ^ j := by rw [pow_two] at ih ⊢; omega
      _ = 2 ^ (j + 1) := (pow_succ' ..).symm

lemma dl_a (m : ℕ → ℕ) (hm : ∀ n, 0 < m n) {K : ℕ} (hK : 0 < K)
    (hfreq : ∀ p > 0, (fr_ m p (2 * p)).card ≤ K)
    (J : ℕ) (hJ : 4 ≤ J) (hJK : 16 * K ≤ J) :
    ∃ ε > (0 : ℝ), ENNReal.ofReal (1 - 2 / (J : ℝ)) ≤
      dimH {x : ℝ | ∀ n : ℕ, ∀ z : ℤ, ε < |x * (m n : ℝ) - z|} := by
  classical
  let q : ℕ := 2 ^ J
  let b : ℕ := 2 ^ (J - 2)
  have hqb : 4 * b = q := by dsimp [q, b]; rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega
  have hb : 1 < b := one_lt_pow₀ (by decide) (by omega)
  have hq : 1 < q := by omega
  have hc : 0 < (1 : ℝ) / (48 * K) := by positivity
  let c : ℝ := 1 / (48 * K)
  let ε : ℝ := c / (2 * q)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεhalf : ε ≤ 1 / 2 := by
    dsimp [ε, c]; rw [div_div, div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 48 * K * q := by exact_mod_cast (by nlinarith : 1 ≤ 48 * K * q)
    linarith
  have hqbig : 16 * K * J ≤ q :=
    (Nat.mul_le_mul_right _ hJK).trans (by simpa only [pow_two, q] using sq_le_two_pow J hJ)
  have hrate : 0 < 1 - 2 / (J : ℝ) := sub_pos.mpr ((div_lt_one (by exact_mod_cast (by omega : 0 < J))).mpr (by exact_mod_cast (by omega : 2 < J)))
  let r : ℝ≥0 := ⟨_, hrate.le⟩
  have hqrp : (q : ℝ) ^ (r : ℝ) = b := by
    have hR : (J : ℝ) * (r : ℝ) = ((J - 2 : ℕ) : ℝ) := by
      change (J : ℝ) * (1 - 2 / (J : ℝ)) = _
      rw [Nat.cast_sub (by omega)]; field_simp; norm_num
    dsimp [q, b]; push_cast
    rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ)), hR, Real.rpow_natCast]
  let F (n : ℕ) := fr_ m (q ^ n) (q ^ (n + 1))
  have hF (n : ℕ) : (F n).card ≤ J * K ∧ (∑ x ∈ F n, x) ≤ 2 * K * q ^ (n + 1) := by
    have h := band_bounds m hfreq (J * n) J
    rw [show (2 : ℕ) ^ (J * n) = q ^ n from pow_mul ..,
      show (2 : ℕ) ^ (J * n + J) = q ^ (n + 1) by rw [show J * n + J = J * (n + 1) by ring, pow_mul]] at h
    exact ⟨h.1, h.2.trans' (Nat.le_add_right _ _)⟩
  have hchildren (n : ℕ) (a : ℝ) :
      ∃ f : Fin b → ℕ, (∀ i, f i < q) ∧ (∀ i j, i ≠ j → f i + 2 ≤ f j ∨ f j + 2 ≤ f i) ∧
        ∀ i (x : ℝ), x ∈ Set.Icc (a + f i * width q c (n + 1)) (a + (f i + 1) * width q c (n + 1)) →
          ∀ M ∈ F n, ∀ z : ℤ, ε < |x * (M : ℝ) - z| := by
    have hwidth := w_p (by omega : 0 < q) hc (n + 1)
    have hm' (M : ℕ) (hM : M ∈ F n) : 0 < M ∧ 2 * ε ≤ (M : ℝ) * width q c (n + 1) := by
      have hMlo := (m_fr.mp hM).1
      refine ⟨(by positivity : 0 < q ^ n).trans_le hMlo, ?_⟩
      calc _ = (q : ℝ) ^ n * width q c (n + 1) := by dsimp [ε, width]; rw [pow_succ]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hMlo) hwidth.le
    have hcount : 3 * ((4 * (b : ℝ) * width q c (n + 1)) * (∑ M ∈ F n, (M : ℝ)) + 2 * (F n).card) ≤ 2 * (b : ℝ) := by
      have hbcast : 4 * (b : ℝ) = q := by exact_mod_cast hqb
      have hFc : ((F n).card : ℝ) ≤ (J : ℝ) * K := by exact_mod_cast (hF n).1
      have hFs : (∑ M ∈ F n, (M : ℝ)) ≤ 2 * (K : ℝ) * (q : ℝ) ^ (n + 1) := by
        simpa using (by exact_mod_cast (hF n).2 : ((∑ M ∈ F n, M : ℕ) : ℝ) ≤ ((2 * K * q ^ (n + 1) : ℕ) : ℝ))
      have hqbig' : 16 * (K : ℝ) * J ≤ q := by exact_mod_cast hqbig
      have hproduct : width q c n * (2 * (K : ℝ) * (q : ℝ) ^ (n + 1)) = (q : ℝ) / 24 := by
        dsimp [width, c]; rw [pow_succ]; field_simp; norm_num
      rw [hbcast, width_succ (by omega)]
      calc _ ≤ 3 * (width q c n * (2 * (K : ℝ) * (q : ℝ) ^ (n + 1)) + 2 * ((J : ℝ) * K)) := by
            gcongr; exact (w_p (by omega) hc _).le
        _ ≤ _ := by rw [hproduct]; nlinarith only [hqbig', hbcast]
    simpa only [hqb] using choose_children b (by omega) (F n) a (width q c (n + 1)) ε hwidth hε hεhalf hm' hcount
  choose child child_lt child_space child_safe using hchildren
  refine ⟨ε, hε, ?_⟩
  rw [ENNReal.ofReal_eq_coe_nnreal hrate.le]
  refine fd_ch hb (by omega) hc hrate hqrp child child_lt child_space fun l hl hpoint j z => ?_
  let n := Nat.log q (m j)
  obtain ⟨i, hi⟩ := hl n
  have hpoint' := hpoint (n + 1)
  rw [hi] at hpoint'
  exact child_safe n (l n) i _ ⟨hpoint'.1, by linarith only [hpoint'.2]⟩ _
    (m_fr.mpr ⟨Nat.pow_log_le_self q (hm j).ne', Nat.lt_pow_succ_log_self hq _, Set.mem_range_self j⟩) z

lemma a_nd {m : ℕ → ℕ} {x ε : ℝ} (hε : 0 < ε)
    (havoid : ∀ n : ℕ, ∀ z : ℤ, ε < |x * (m n : ℝ) - z|) :
    ¬ Dense (Set.range fun n => (↑(x * m n) : AddCircle (1 : ℝ))) := by
  intro hd
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.mp (hd (0 : AddCircle (1 : ℝ))) ε hε
  rw [dist_zero_left, UnitAddCircle.norm_eq] at hn
  exact (havoid n _).not_ge hn.le

lemma pdm_b (m : ℕ → ℕ) (hm : ∀ n, 0 < m n) (hlac : IsLacunary m) :
    dimH {ξ : ℝ | ¬ Dense (Set.range fun n => (↑(ξ * m n) : AddCircle (1 : ℝ)))} = 1 := by
  let X := {ξ : ℝ | ¬ Dense (Set.range fun n => (↑(ξ * m n) : AddCircle (1 : ℝ)))}
  have hu : dimH X ≤ (1 : ℝ≥0∞) := (dimH_mono (Set.subset_univ X)).trans_eq (by simp [Real.dimH_univ_eq_finrank])
  obtain ⟨K, hK, hfreq⟩ := lb_c m hm hlac
  have hlarge : ∀ᶠ J : ℕ in atTop, ENNReal.ofReal (1 - 2 / (J : ℝ)) ≤ dimH X := by
    filter_upwards [eventually_ge_atTop (max 4 (16 * K))] with J hJ
    obtain ⟨ε, hε, hb⟩ := dl_a m hm hK hfreq J ((le_max_left _ _).trans hJ) ((le_max_right _ _).trans hJ)
    exact hb.trans (dimH_mono fun _ hx => a_nd hε hx)
  have hlim : Tendsto (fun J : ℕ => 1 - 2 / (J : ℝ)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul 2)
  have hlim' : Tendsto (fun J : ℕ => ENNReal.ofReal (1 - 2 / (J : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, Function.comp_def, ENNReal.ofReal_one] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  exact hu.antisymm (le_of_tendsto_of_tendsto hlim' tendsto_const_nhds hlarge)

end LI

theorem OMA.solution : type_of% @Bugeaud06.pollington_de_mathan :=
  LI.pdm_b
