import OMAStatements.S_arxiv_1810_07326

/-!
Proof of Theorem 1 of Stanley-Zanello, A note on the asymptotics of the number of O-sequences of given length.
Lower bound: nonincreasing sequences (1, h_1 >= h_2 >= ...) are O-sequences (explicit multicomplex), and there are
at least 2^(sqrt n - 1) of them. Upper bound: Macaulay's theorem in the case h_i <= i makes the sequence nonincreasing
from some index j < 2 sqrt n + 2 on, and such sequences are counted by an explicit injection.
-/

open OMA.S_arxiv_1810_07326

namespace Ax1810Proof

section
open Finset
lemma subs_apply (u : ℕ →₀ ℕ) (y z : ℕ) :
    (u - Finsupp.single y 1 : ℕ →₀ ℕ) z = u z - (if y = z then 1 else 0) := by
  rw [Finsupp.tsub_apply, Finsupp.single_apply]

lemma deg_sub_single (u : ℕ →₀ ℕ) (y : ℕ) (hy : y ∈ u.support) :
    (u - Finsupp.single y 1).degree + 1 = u.degree := by
  have hle : Finsupp.single y 1 ≤ u := by
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hy)
  conv_rhs => rw [← tsub_add_cancel_of_le hle]
  rw [map_add, Finsupp.degree_single]

lemma subs_injOn (x : ℕ) (A : Finset (ℕ →₀ ℕ)) (hA : ∀ u ∈ A, x ∈ u.support) :
    Set.InjOn (fun u : ℕ →₀ ℕ => u - Finsupp.single x 1) (A : Set (ℕ →₀ ℕ)) := by
  intro u hu v hv huv
  have hu' := Finsupp.mem_support_iff.mp (hA u hu)
  have hv' := Finsupp.mem_support_iff.mp (hA v hv)
  ext z
  have := DFunLike.congr_fun huv z
  simp only [subs_apply] at this
  split_ifs at this with h
  · subst h; omega
  · omega

theorem key (d : ℕ) : ∀ (V : Finset ℕ) (S T : Finset (ℕ →₀ ℕ)),
    (∀ u ∈ S, u.degree = d + 1) → (∀ u ∈ S, u.support ⊆ V) →
    (∀ u ∈ S, ∀ y ∈ u.support, u - Finsupp.single y 1 ∈ T) → T.card ≤ d →
    S.card ≤ T.card := by
  induction d using Nat.strong_induction_on with
  | _ d IHd =>
  intro V
  induction V using Finset.induction_on with
  | empty =>
    intro S T hdeg hsupp _ _
    have hS : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have h0 : u = 0 := by
        ext z
        by_contra hz
        have := hsupp u hu (Finsupp.mem_support_iff.mpr hz)
        simp at this
      have := hdeg u hu
      rw [h0] at this
      simp at this
    simp [hS]
  | insert x V hxV IHV =>
    intro S T hdeg hsupp hsh hT
    classical
    have hTc := Finset.card_filter_add_card_filter_not (s := T) (fun t => x ∈ t.support)
    have hSc := Finset.card_filter_add_card_filter_not (s := S) (fun t => x ∈ t.support)
    have hT1 : ((T.filter (fun t => x ∈ t.support)).image
        (fun u => u - Finsupp.single x 1)).card = (T.filter (fun t => x ∈ t.support)).card :=
      Finset.card_image_of_injOn (subs_injOn x _ (fun u hu => (Finset.mem_filter.mp hu).2))
    have hS1 : ((S.filter (fun t => x ∈ t.support)).image
        (fun u => u - Finsupp.single x 1)).card = (S.filter (fun t => x ∈ t.support)).card :=
      Finset.card_image_of_injOn (subs_injOn x _ (fun u hu => (Finset.mem_filter.mp hu).2))
    have hS0 : ∀ u ∈ S.filter (fun t => ¬ x ∈ t.support), ∀ y ∈ u.support,
        u - Finsupp.single y 1 ∈ T.filter (fun t => ¬ x ∈ t.support) := by
      intro u hu y _
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨hsh u hu.1 y ‹_›, ?_⟩
      have hx := hu.2
      rw [Finsupp.mem_support_iff, not_not] at hx ⊢
      rw [subs_apply, hx]
      simp
    have hT0le := Finset.card_filter_le T (fun t => ¬ x ∈ t.support)
    by_cases hcase : d ≤ ((T.filter (fun t => x ∈ t.support)).image
        (fun u => u - Finsupp.single x 1)).card
    · have hT0 : T.filter (fun t => ¬ x ∈ t.support) = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      have hS0e : S.filter (fun t => ¬ x ∈ t.support) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        have hne : u.support.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
          intro h0
          have := hdeg u (Finset.mem_filter.mp hu).1
          rw [h0] at this
          simp at this
        obtain ⟨y, hy⟩ := hne
        have := hS0 u hu y hy
        rw [hT0] at this
        simp at this
      rw [hS0e, Finset.card_empty, add_zero, ← hS1] at hSc
      rw [← hSc]
      apply Finset.card_le_card
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      rw [Finset.mem_filter] at hu
      exact hsh u hu.1 x hu.2
    · rw [not_le] at hcase
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      have h1 := IHd e (by omega) (insert x V)
        ((S.filter (fun t => x ∈ t.support)).image (fun u => u - Finsupp.single x 1))
        ((T.filter (fun t => x ∈ t.support)).image (fun u => u - Finsupp.single x 1))
        ?_ ?_ ?_ (by omega)
      · have h0 := IHV (S.filter (fun t => ¬ x ∈ t.support))
          (T.filter (fun t => ¬ x ∈ t.support)) ?_ ?_ hS0 (by omega)
        · omega
        · intro u hu
          exact hdeg u (Finset.mem_filter.mp hu).1
        · intro u hu z hz
          rw [Finset.mem_filter] at hu
          have hz' := hsupp u hu.1 hz
          rw [Finset.mem_insert] at hz'
          rcases hz' with h | h
          · subst h; exact absurd hz hu.2
          · exact h
      · intro v hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        rw [Finset.mem_filter] at hu
        have := deg_sub_single u x hu.2
        rw [hdeg u hu.1] at this
        omega
      · intro v hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        rw [Finset.mem_filter] at hu
        intro z hz
        apply hsupp u hu.1
        rw [Finsupp.mem_support_iff] at hz ⊢
        rw [subs_apply] at hz
        omega
      · intro v hv y hy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        rw [Finset.mem_filter] at hu
        have hux := Finsupp.mem_support_iff.mp hu.2
        have hvy := Finsupp.mem_support_iff.mp hy
        rw [subs_apply] at hvy
        have huy : y ∈ u.support := by
          rw [Finsupp.mem_support_iff]; omega
        rw [Finset.mem_image]
        refine ⟨u - Finsupp.single y 1, Finset.mem_filter.mpr ⟨hsh u hu.1 y huy, ?_⟩, ?_⟩
        · rw [Finsupp.mem_support_iff, subs_apply]
          rcases eq_or_ne x y with hxy | hxy
          · subst hxy
            rw [if_pos rfl] at hvy ⊢
            omega
          · rw [if_neg (Ne.symm hxy)]
            omega
        · ext z
          simp only [subs_apply]
          split_ifs <;> omega

/-- Macaulay's theorem in the special case `h_i ≤ i`. -/
theorem fVector_succ_le (Δ : Finset (ℕ →₀ ℕ)) (hΔ : IsMulticomplex Δ) (i : ℕ)
    (hi : fVector Δ i ≤ i) : fVector Δ (i + 1) ≤ fVector Δ i := by
  classical
  unfold fVector at hi ⊢
  refine key i ((Δ.filter fun m => m.degree = i + 1).biUnion Finsupp.support) _ _ ?_ ?_ ?_ hi
  · intro u hu
    exact (Finset.mem_filter.mp hu).2
  · intro u hu z hz
    exact Finset.mem_biUnion.mpr ⟨u, hu, hz⟩
  · intro u hu y hy
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨hΔ u hu.1 _ tsub_le_self, ?_⟩
    have := deg_sub_single u y hy
    omega


end

section
open Finset
lemma cs_anti {h : ℕ → ℕ} {J : ℕ} (hA : ∀ i, J ≤ i → h (i + 1) ≤ h i) {a : ℕ} (ha : J ≤ a) :
    ∀ b, a ≤ b → h b ≤ h a := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (hA b (ha.trans hab)).trans ih

lemma cs_mul {h : ℕ → ℕ} {J n : ℕ} (hS : ∀ N, ∑ i ∈ range N, h i ≤ n)
    (hA : ∀ i, J ≤ i → h (i + 1) ≤ h i) {a i : ℕ} (ha : J ≤ a) (hai : a ≤ i) :
    (i + 1 - a) * h i ≤ n := by
  have h1 : ∑ j ∈ Ico a (i + 1), h i ≤ ∑ j ∈ Ico a (i + 1), h j :=
    sum_le_sum fun j hj => by
      rw [mem_Ico] at hj
      exact cs_anti hA (ha.trans hj.1) i (by omega)
  have h2 : ∑ j ∈ Ico a (i + 1), h j ≤ ∑ j ∈ range (i + 1), h j :=
    sum_le_sum_of_subset (by intro j hj; simp only [mem_Ico, mem_range] at hj ⊢; omega)
  have h3 := hS (i + 1)
  simp only [sum_const, Nat.card_Ico, smul_eq_mul] at h1
  linarith

lemma cs_le_n {h : ℕ → ℕ} {n : ℕ} (hS : ∀ N, ∑ i ∈ range N, h i ≤ n) (i : ℕ) : h i ≤ n :=
  (single_le_sum (fun j _ => Nat.zero_le (h j)) (by simp : i ∈ range (i + 1))).trans (hS (i + 1))

lemma cs_zero {h : ℕ → ℕ} {J n : ℕ} (hS : ∀ N, ∑ i ∈ range N, h i ≤ n)
    (hA : ∀ i, J ≤ i → h (i + 1) ≤ h i) {i : ℕ} (hi : J + n ≤ i) : h i = 0 := by
  have h1 := cs_mul hS hA (le_refl J) (show J ≤ i by omega)
  by_contra hne
  have h2 : i + 1 - J ≤ (i + 1 - J) * h i := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
  omega

lemma cs_K {h : ℕ → ℕ} {J n : ℕ} (hS : ∀ N, ∑ i ∈ range N, h i ≤ n)
    (hA : ∀ i, J ≤ i → h (i + 1) ≤ h i) {i : ℕ} (hi : J + (Nat.sqrt n + 1) ≤ i) :
    h i ≤ Nat.sqrt n + 1 := by
  have h1 := cs_mul hS hA (a := i - (Nat.sqrt n + 1)) (i := i) (by omega) (by omega)
  have h2 : i + 1 - (i - (Nat.sqrt n + 1)) = Nat.sqrt n + 2 := by omega
  rw [h2] at h1
  by_contra hc
  push_neg at hc
  have h3 := Nat.lt_succ_sqrt n
  have h4 : (Nat.sqrt n + 2) * (Nat.sqrt n + 1) ≤ (Nat.sqrt n + 2) * h i :=
    Nat.mul_le_mul_left _ hc.le
  simp only [Nat.succ_eq_add_one] at h3
  nlinarith

lemma cs_cnt_le (a n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Ico a (a + n)).filter p).card ≤ n :=
  (card_filter_le _ _).trans (by simp)

lemma cs_key {n J : ℕ} {h h' : ℕ → ℕ}
    (hA : ∀ i, J ≤ i → h (i + 1) ≤ h i)
    (hS' : ∀ N, ∑ i ∈ range N, h' i ≤ n) (hA' : ∀ i, J ≤ i → h' (i + 1) ≤ h' i)
    (hcnt : ∀ v, v < Nat.sqrt n + 1 →
      ((Ico (J + (Nat.sqrt n + 1)) (J + (Nat.sqrt n + 1) + n)).filter (fun j => v + 1 ≤ h j)).card =
      ((Ico (J + (Nat.sqrt n + 1)) (J + (Nat.sqrt n + 1) + n)).filter (fun j => v + 1 ≤ h' j)).card)
    {i : ℕ} (hi : J + (Nat.sqrt n + 1) ≤ i) : ¬ h i < h' i := by
  intro hlt
  have hK := cs_K hS' hA' hi
  have hin : i < J + (Nat.sqrt n + 1) + n := by
    by_contra hc
    have := cs_zero hS' hA' (i := i) (by omega)
    omega
  have hsub : (Ico (J + (Nat.sqrt n + 1)) (J + (Nat.sqrt n + 1) + n)).filter
        (fun j => h i + 1 ≤ h j) ⊂
      (Ico (J + (Nat.sqrt n + 1)) (J + (Nat.sqrt n + 1) + n)).filter
        (fun j => h i + 1 ≤ h' j) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, ?_, ?_⟩
      · simp only [mem_filter, mem_Ico]
        exact ⟨⟨hi, hin⟩, hlt⟩
      · simp only [mem_filter, mem_Ico, not_and]
        intro _
        omega
    · intro j hj
      simp only [mem_filter, mem_Ico] at hj ⊢
      have hji : j < i := by
        by_contra hc
        have := cs_anti hA (a := i) (by omega) j (by omega)
        omega
      refine ⟨hj.1, ?_⟩
      have := cs_anti hA' (a := j) (by omega) i hji.le
      omega
  have := card_lt_card hsub
  rw [hcnt (h i) (by omega)] at this
  exact lt_irrefl _ this

open Finset in
/-- Counting lemma: sequences whose sums are at most `n` that are antitone from index `J` on. -/
theorem count_seq (n J : ℕ) :
    {h : ℕ → ℕ | (∀ N, ∑ i ∈ Finset.range N, h i ≤ n) ∧ ∀ i, J ≤ i → h (i + 1) ≤ h i}.Finite ∧
    {h : ℕ → ℕ | (∀ N, ∑ i ∈ Finset.range N, h i ≤ n) ∧ ∀ i, J ≤ i → h (i + 1) ≤ h i}.ncard
      ≤ (n + 1) ^ (J + 2 * (Nat.sqrt n + 1)) := by
  let Φ : (ℕ → ℕ) → (Fin (J + (Nat.sqrt n + 1)) → Fin (n + 1)) × (Fin (Nat.sqrt n + 1) → Fin (n + 1)) :=
    fun h => (fun i => ⟨min (h i) n, Nat.lt_succ_of_le (min_le_right _ _)⟩,
      fun v => ⟨min ((Ico (J + (Nat.sqrt n + 1)) (J + (Nat.sqrt n + 1) + n)).filter
        (fun j => v.1 + 1 ≤ h j)).card n, Nat.lt_succ_of_le (min_le_right _ _)⟩)
  have hinj : Set.InjOn Φ
      {h : ℕ → ℕ | (∀ N, ∑ i ∈ Finset.range N, h i ≤ n) ∧ ∀ i, J ≤ i → h (i + 1) ≤ h i} := by
    intro h hh h' hh' heq
    obtain ⟨hS, hA⟩ := hh
    obtain ⟨hS', hA'⟩ := hh'
    have e1 := congrArg Prod.fst heq
    have e2 := congrArg Prod.snd heq
    have hlow : ∀ i, i < J + (Nat.sqrt n + 1) → h i = h' i := by
      intro i hi
      have := congrArg (fun f => (f ⟨i, hi⟩).1) e1
      simp only [Φ] at this
      rw [min_eq_left (cs_le_n hS i), min_eq_left (cs_le_n hS' i)] at this
      exact this
    have hcnt : ∀ v, v < Nat.sqrt n + 1 →
        ((Ico (J + (Nat.sqrt n + 1)) (J + (Nat.sqrt n + 1) + n)).filter (fun j => v + 1 ≤ h j)).card =
        ((Ico (J + (Nat.sqrt n + 1)) (J + (Nat.sqrt n + 1) + n)).filter (fun j => v + 1 ≤ h' j)).card := by
      intro v hv
      have := congrArg (fun f => (f ⟨v, hv⟩).1) e2
      simp only [Φ] at this
      rw [min_eq_left (cs_cnt_le _ _ _), min_eq_left (cs_cnt_le _ _ _)] at this
      exact this
    funext i
    by_cases hi : i < J + (Nat.sqrt n + 1)
    · exact hlow i hi
    · rcases lt_trichotomy (h i) (h' i) with hl | he | hg
      · exact absurd hl (cs_key hA hS' hA' hcnt (by omega))
      · exact he
      · exact absurd hg (cs_key hA' hS hA (fun v hv => (hcnt v hv).symm) (by omega))
  refine ⟨Set.Finite.of_finite_image (Set.toFinite _) hinj, ?_⟩
  rw [← hinj.ncard_image]
  calc (Φ '' _).ncard
      ≤ (Set.univ : Set ((Fin (J + (Nat.sqrt n + 1)) → Fin (n + 1)) ×
          (Fin (Nat.sqrt n + 1) → Fin (n + 1)))).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _)
    _ = (n + 1) ^ (J + 2 * (Nat.sqrt n + 1)) := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_fun]
        simp only [Fintype.card_fin]
        rw [← pow_add]
        congr 1
        omega

end

open Finset in
theorem osec_of_antitone (n N : ℕ) (h : ℕ → ℕ) (h0 : h 0 = 1)
    (hanti : ∀ i, 1 ≤ i → h (i + 1) ≤ h i) (hN : ∀ i, N < i → h i = 0)
    (hsum : ∑ i ∈ range (N + 1), h i = n) : IsOSequence n h := by
  have hmono : ∀ a b, 1 ≤ a → a ≤ b → h b ≤ h a := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih => exact (hanti b (le_trans ha hab)).trans ih
  let Δ : Finset (ℕ →₀ ℕ) := insert 0 ((Icc 1 N).biUnion fun i => (range (h i)).image fun j => Finsupp.single j i)
  have memΔ : ∀ m, m ∈ Δ ↔ m = 0 ∨ ∃ i j, 1 ≤ i ∧ i ≤ N ∧ j < h i ∧ m = Finsupp.single j i := by
    intro m
    simp only [Δ, mem_insert, mem_biUnion, mem_Icc, mem_image, mem_range]
    constructor
    · rintro (h1 | ⟨i, ⟨h1, h2⟩, j, h3, h4⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨i, j, h1, h2, h3, h4.symm⟩
    · rintro (h1 | ⟨i, j, h1, h2, h3, h4⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨i, ⟨h1, h2⟩, j, h3, h4.symm⟩
  have hfv : ∀ i, fVector Δ i = h i := by
    intro i
    unfold fVector
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [h0]
      have : Δ.filter (fun m => m.degree = 0) = {0} := by
        ext m
        simp only [mem_filter, mem_singleton, memΔ]
        constructor
        · rintro ⟨h1 | ⟨i, j, h1, h2, h3, rfl⟩, h4⟩
          · exact h1
          · simp [Finsupp.degree_single] at h4; omega
        · rintro rfl; exact ⟨Or.inl rfl, by simp⟩
      rw [this]; rfl
    · have : Δ.filter (fun m => m.degree = i) = (range (h i)).image fun j => Finsupp.single j i := by
        ext m
        simp only [mem_filter, mem_image, mem_range, memΔ]
        constructor
        · rintro ⟨h1 | ⟨i', j, h1, h2, h3, rfl⟩, h4⟩
          · subst h1; simp at h4; omega
          · simp [Finsupp.degree_single] at h4
            subst h4
            exact ⟨j, h3, rfl⟩
        · rintro ⟨j, h1, rfl⟩
          refine ⟨Or.inr ⟨i, j, hi, ?_, h1, rfl⟩, by simp [Finsupp.degree_single]⟩
          by_contra hc
          rw [hN i (by omega)] at h1; omega
      rw [this, card_image_of_injective _ (fun a b hab => by
        have := congrArg (fun f => f a) hab
        simp [Finsupp.single_apply, Nat.pos_iff_ne_zero.mp hi] at this
        simpa [eq_comm] using this)]
      simp
  refine ⟨Δ, ⟨0, by simp [Δ]⟩, ?_, ?_, fun i => (hfv i).symm⟩
  · intro m hm m' hm'
    rw [memΔ] at hm ⊢
    rcases hm with rfl | ⟨i, j, h1, h2, h3, rfl⟩
    · left; exact le_zero_iff.mp hm'
    · by_cases hz : m' = 0
      · exact Or.inl hz
      · right
        have hsupp : ∀ k, k ≠ j → m' k = 0 := by
          intro k hk
          have := hm' k
          simpa [Finsupp.single_apply, Ne.symm hk] using this
        have hm'eq : m' = Finsupp.single j (m' j) := by
          ext k
          by_cases hk : k = j
          · subst hk; simp
          · simp [Finsupp.single_apply, Ne.symm hk, hsupp k hk]
        have hj : m' j ≤ i := by simpa using hm' j
        have hpos : 1 ≤ m' j := by
          by_contra hc
          apply hz; rw [hm'eq]; simp; omega
        exact ⟨m' j, j, hpos, hj.trans h2, lt_of_lt_of_le h3 (hmono _ _ hpos hj), hm'eq⟩
  · rw [← hsum]
    rw [card_eq_sum_card_fiberwise (f := fun m => m.degree) (t := range (N + 1))]
    · apply sum_congr rfl
      intro i _
      exact hfv i
    · intro m hm
      rw [Finset.mem_coe, memΔ] at hm
      rcases hm with rfl | ⟨i, j, h1, h2, h3, rfl⟩
      · simp
      · simp [Finsupp.degree_single]; omega


-- MY PART

open Finset in
theorem osec_partial (n : ℕ) (h : ℕ → ℕ) (hh : IsOSequence n h) (N : ℕ) :
    ∑ i ∈ range N, h i ≤ n := by
  obtain ⟨Δ, -, -, hc, hf⟩ := hh
  have h1 : (Δ.filter (fun m : ℕ →₀ ℕ => m.degree < N)).card =
      ∑ i ∈ range N, ((Δ.filter (fun m : ℕ →₀ ℕ => m.degree < N)).filter (fun m : ℕ →₀ ℕ => m.degree = i)).card :=
    card_eq_sum_card_fiberwise (f := fun m : ℕ →₀ ℕ => m.degree) (t := range N)
      (fun m hm => by simpa using (mem_filter.mp hm).2)
  have h2 : ∀ i ∈ range N, ((Δ.filter (fun m : ℕ →₀ ℕ => m.degree < N)).filter (fun m : ℕ →₀ ℕ => m.degree = i)).card
      = h i := by
    intro i hi
    rw [hf i]
    unfold fVector
    congr 1
    ext m
    simp only [mem_filter, mem_range] at hi ⊢
    constructor
    · rintro ⟨⟨a, _⟩, c⟩; exact ⟨a, c⟩
    · rintro ⟨a, c⟩; exact ⟨⟨a, by omega⟩, c⟩
  rw [← hc]
  calc ∑ i ∈ range N, h i = ∑ i ∈ range N, ((Δ.filter (fun m : ℕ →₀ ℕ => m.degree < N)).filter (fun m : ℕ →₀ ℕ => m.degree = i)).card :=
        sum_congr rfl (fun i hi => (h2 i hi).symm)
    _ = (Δ.filter (fun m : ℕ →₀ ℕ => m.degree < N)).card := h1.symm
    _ ≤ Δ.card := card_le_card (filter_subset _ _)

open Finset in
theorem osec_mem_A (n : ℕ) (h : ℕ → ℕ) (hh : IsOSequence n h) :
    ∀ i, 2 * Nat.sqrt n + 2 ≤ i → h (i + 1) ≤ h i := by
  set J := 2 * Nat.sqrt n + 2 with hJ
  have hΔ := hh
  obtain ⟨Δ, -, hmc, hc, hf⟩ := hh
  have hM : ∀ i, h i ≤ i → h (i + 1) ≤ h i := by
    intro i hi
    rw [hf i] at hi
    rw [hf (i+1), hf i]
    exact fVector_succ_le Δ hmc i hi
  -- some j ≤ J has h j ≤ j
  have hex : ∃ j, j ≤ J ∧ h j ≤ j := by
    by_contra hcon
    push_neg at hcon
    have hs := osec_partial n h hΔ (J + 1)
    have hge : ∑ i ∈ range (J + 1), (i + 1) ≤ ∑ i ∈ range (J + 1), h i :=
      sum_le_sum (fun i hi => hcon i (by simp at hi; omega))
    have hgauss := Finset.sum_range_id_mul_two (J + 1)
    have hsum1 : ∑ i ∈ range (J + 1), (i + 1) = ∑ i ∈ range (J + 1), i + (J + 1) := by
      rw [Finset.sum_add_distrib]; simp
    have hlt := Nat.lt_succ_sqrt n
    have h3 : (J + 1) * (J + 2) ≤ 2 * n := by
      simp only [Nat.add_sub_cancel] at hgauss
      nlinarith [hgauss, hsum1, hge, hs]
    nlinarith [Nat.lt_succ_sqrt n]
  obtain ⟨j, hjJ, hj⟩ := hex
  have hind : ∀ t, h (j + t) ≤ j + t := by
    intro t
    induction t with
    | zero => simpa using hj
    | succ t ih =>
      have := hM _ ih
      calc h (j + (t+1)) = h (j + t + 1) := rfl
        _ ≤ h (j + t) := this
        _ ≤ j + t := ih
        _ ≤ j + (t + 1) := by omega
  intro i hi
  obtain ⟨t, rfl⟩ : ∃ t, i = j + t := ⟨i - j, by omega⟩
  exact hM _ (hind t)

theorem upper_count (n : ℕ) : {h : ℕ → ℕ | IsOSequence n h}.Finite ∧
    L n ≤ (n + 1) ^ (2 * Nat.sqrt n + 2 + 2 * (Nat.sqrt n + 1)) := by
  have hsub : {h : ℕ → ℕ | IsOSequence n h} ⊆
      {h : ℕ → ℕ | (∀ N, ∑ i ∈ Finset.range N, h i ≤ n) ∧
        ∀ i, 2 * Nat.sqrt n + 2 ≤ i → h (i + 1) ≤ h i} :=
    fun h hh => ⟨osec_partial n h hh, osec_mem_A n h hh⟩
  obtain ⟨hfin, hcard⟩ := count_seq n (2 * Nat.sqrt n + 2)
  exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hcard⟩

-- MY PART 3

open Finset

/-- shadow count: number of elements of `S` that are at least `i`. -/
def gS (S : Finset ℕ) (i : ℕ) : ℕ := (S.filter (fun s => i ≤ s)).card

theorem gS_step (S : Finset ℕ) (s : ℕ) :
    gS S s = gS S (s + 1) + (if s ∈ S then 1 else 0) := by
  unfold gS
  by_cases hs : s ∈ S
  · have : S.filter (fun t => s ≤ t) = insert s (S.filter (fun t => s + 1 ≤ t)) := by
      ext t; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases ht : t = s
        · exact Or.inl ht
        · exact Or.inr ⟨h1, by omega⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hs, le_rfl⟩
        · exact ⟨h1, by omega⟩
    rw [this, card_insert_of_notMem (by simp)]; simp [hs]
  · have : S.filter (fun t => s ≤ t) = S.filter (fun t => s + 1 ≤ t) := by
      ext t; simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have : t ≠ s := fun h => hs (h ▸ h1)
        omega
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    rw [this]; simp [hs]

/-- the sequence attached to a subset `S` of `{2..k}` (for length `n`). -/
def hSeq (n k : ℕ) (S : Finset ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 1 else if i = 1 then n - 1 - ∑ t ∈ Ico 2 (k + 1), gS S t else gS S i

theorem hSeq_osec (n k : ℕ) (hk : 1 ≤ k) (hkn : k * k ≤ n) (S : Finset ℕ) (hsub : S ⊆ Ico 2 (k + 1)) :
    IsOSequence n (hSeq n k S) := by
  have hg : ∀ i, gS S i ≤ k - 1 := by
    intro i
    calc gS S i ≤ S.card := card_le_card (filter_subset _ _)
      _ ≤ (Ico 2 (k + 1)).card := card_le_card hsub
      _ = k - 1 := by simp
  have hsumle : ∑ t ∈ Ico 2 (k + 1), gS S t ≤ (k - 1) * (k - 1) := by
    calc ∑ t ∈ Ico 2 (k + 1), gS S t ≤ ∑ t ∈ Ico 2 (k + 1), (k - 1) := sum_le_sum (fun t _ => hg t)
      _ = (k - 1) * (k - 1) := by simp
  have h1big : k - 1 ≤ n - 1 - ∑ t ∈ Ico 2 (k + 1), gS S t := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hsumle ⊢
    have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
    omega
  apply osec_of_antitone n k
  · simp [hSeq]
  · intro i hi
    by_cases h1 : i = 1
    · subst h1
      have : hSeq n k S 2 = gS S 2 := by simp [hSeq]
      rw [this]
      have : hSeq n k S 1 = n - 1 - ∑ t ∈ Ico 2 (k + 1), gS S t := by simp [hSeq]
      rw [this]
      exact (hg 2).trans h1big
    · have e1 : hSeq n k S i = gS S i := by
        unfold hSeq; rw [if_neg (by omega), if_neg h1]
      have e2 : hSeq n k S (i + 1) = gS S (i + 1) := by
        unfold hSeq; rw [if_neg (by omega), if_neg (by omega)]
      rw [e1, e2]
      unfold gS
      apply card_le_card
      intro t; simp only [mem_filter]; rintro ⟨a, b⟩; exact ⟨a, by omega⟩
  · intro i hi
    have : hSeq n k S i = gS S i := by
      unfold hSeq; rw [if_neg (by omega), if_neg (by omega)]
    rw [this]
    unfold gS
    rw [card_eq_zero, filter_eq_empty_iff]
    intro t ht
    have := (mem_Ico.mp (hsub ht)).2
    omega
  · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
      Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have hI : ∑ t ∈ Ico (0 + 1 + 1) (k + 1), hSeq n k S t = ∑ t ∈ Ico 2 (k + 1), gS S t := by
      apply sum_congr rfl
      intro t ht
      have := (mem_Ico.mp ht).1
      unfold hSeq; rw [if_neg (by omega), if_neg (by omega)]
    rw [hI]
    have e0 : hSeq n k S 0 = 1 := by simp [hSeq]
    have e1 : hSeq n k S (0 + 1) = n - 1 - ∑ t ∈ Ico 2 (k + 1), gS S t := by simp [hSeq]
    rw [e0, e1]
    have hsn : ∑ t ∈ Ico 2 (k + 1), gS S t + 1 ≤ n := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hsumle
      nlinarith
    omega



theorem hSeq_inj (n k : ℕ) (S S' : Finset ℕ) (hsub : S ⊆ Ico 2 (k + 1)) (hsub' : S' ⊆ Ico 2 (k + 1))
    (h : hSeq n k S = hSeq n k S') : S = S' := by
  have key : ∀ s ∈ Ico 2 (k + 1), (s ∈ S ↔ s ∈ S') := by
    intro s hs
    have hs2 := (mem_Ico.mp hs).1
    have e : ∀ T : Finset ℕ, ∀ i, 2 ≤ i → hSeq n k T i = gS T i := by
      intro T i hi
      unfold hSeq; rw [if_neg (by omega), if_neg (by omega)]
    have a1 := congrFun h s
    have a2 := congrFun h (s + 1)
    rw [e S s hs2, e S' s hs2] at a1
    rw [e S (s + 1) (by omega), e S' (s + 1) (by omega)] at a2
    have b1 := gS_step S s
    have b2 := gS_step S' s
    by_cases h1 : s ∈ S <;> by_cases h2 : s ∈ S' <;> simp_all
  ext s
  constructor
  · intro hs; exact (key s (hsub hs)).1 hs
  · intro hs; exact (key s (hsub' hs)).2 hs

theorem lower_big (n k : ℕ) (hk : 2 ≤ k) (hkn : k * k ≤ n) : 2 ^ (k - 1) ≤ L n := by
  obtain ⟨hfin, -⟩ := upper_count n
  have hmaps : ∀ S ∈ ((Ico 2 (k + 1)).powerset : Set (Finset ℕ)), hSeq n k S ∈ {h : ℕ → ℕ | IsOSequence n h} := by
    intro S hS
    exact hSeq_osec n k (by omega) hkn S (mem_powerset.mp hS)
  have hinj : Set.InjOn (hSeq n k) ((Ico 2 (k + 1)).powerset : Set (Finset ℕ)) := by
    intro S hS S' hS' h
    exact hSeq_inj n k S S' (mem_powerset.mp hS) (mem_powerset.mp hS') h
  have := Set.ncard_le_ncard_of_injOn (hSeq n k) hmaps hinj hfin
  rw [Set.ncard_coe_finset, card_powerset] at this
  simpa [L] using this

theorem lower_two (n : ℕ) (hn : 3 ≤ n) : 2 ≤ L n := by
  obtain ⟨hfin, -⟩ := upper_count n
  let a : ℕ → ℕ := fun i => if i = 0 then 1 else if i = 1 then n - 1 else 0
  let b : ℕ → ℕ := fun i => if i = 0 then 1 else if i = 1 then n - 2 else if i = 2 then 1 else 0
  have ha : IsOSequence n a := by
    apply osec_of_antitone n 1
    · simp [a]
    · intro i hi; simp only [a]; split_ifs <;> simp_all <;> omega
    · intro i hi; simp only [a]; split_ifs <;> simp_all <;> omega
    · simp [a, Finset.sum_range_succ]; omega
  have hb : IsOSequence n b := by
    apply osec_of_antitone n 2
    · simp [b]
    · intro i hi; simp only [b]; split_ifs <;> simp_all <;> omega
    · intro i hi; simp only [b]; split_ifs <;> simp_all <;> omega
    · simp [b, Finset.sum_range_succ]; omega
  have hne : a ≠ b := by
    intro h; have := congrFun h 2; simp [a, b] at this
  have hsub : ({a, b} : Set (ℕ → ℕ)) ⊆ {h : ℕ → ℕ | IsOSequence n h} := by
    intro x hx; rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_pair hne] at this
  exact this

theorem main_thm : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 2 < n →
    Real.exp (c₁ * Real.sqrt n) ≤ (L n : ℝ) ∧ (L n : ℝ) ≤ Real.exp (c₂ * Real.sqrt n * Real.log n) := by
  refine ⟨1 / 8, 20, by norm_num, by norm_num, fun n hn => ⟨?_, ?_⟩⟩
  · have hn0 : (0:ℝ) ≤ n := by positivity
    by_cases h16 : n < 16
    · have h2 : (2:ℝ) ≤ L n := by exact_mod_cast lower_two n (by omega)
      have hs : Real.sqrt n < 4 := by
        rw [Real.sqrt_lt' (by norm_num)]; exact_mod_cast (by omega : n < 4 ^ 2)
      have hx : Real.exp (1 / 8 * Real.sqrt n) ≤ 2 := by
        have h1 : 1 / 8 * Real.sqrt n < 1 := by linarith
        have h0 : 0 < 1 / 8 * Real.sqrt n := by
          have : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
          positivity
        have := Real.exp_bound_div_one_sub_of_interval' h0 h1
        have h3 : 1 / (1 - 1 / 8 * Real.sqrt n) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        linarith
      linarith
    · have hk : 4 ≤ Nat.sqrt n := by
        rw [Nat.le_sqrt]; omega
      have hL := lower_big n (Nat.sqrt n) (by omega) (Nat.sqrt_le n)
      have hL' : ((2:ℝ) ^ (Nat.sqrt n - 1)) ≤ (L n : ℝ) := by exact_mod_cast hL
      refine le_trans ?_ hL'
      set k := Nat.sqrt n with hkdef
      have hsq : Real.sqrt n < (k : ℝ) + 1 := by
        rw [Real.sqrt_lt' (by positivity)]
        exact_mod_cast Nat.lt_succ_sqrt' n
      have hsq4 : (4:ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 4 ^ 2 ≤ n)
      have h2 : (2:ℝ) ^ (k - 1) = Real.exp (((k - 1 : ℕ) : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h2]
      apply Real.exp_le_exp.mpr
      have hk1 : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hk1]
      have hl := Real.log_two_gt_d9
      nlinarith
  · have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    obtain ⟨-, hU⟩ := upper_count n
    set s := Nat.sqrt n with hs
    have hU' : (L n : ℝ) ≤ ((n : ℝ) + 1) ^ (2 * s + 2 + 2 * (s + 1)) := by exact_mod_cast hU
    refine le_trans hU' ?_
    have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have hexp : ((n : ℝ) + 1) ^ (2 * s + 2 + 2 * (s + 1))
        = Real.exp (((2 * s + 2 + 2 * (s + 1) : ℕ) : ℝ) * Real.log ((n : ℝ) + 1)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [hexp]
    apply Real.exp_le_exp.mpr
    have hsq1 : (1:ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt' (by norm_num)]; simpa using (by linarith : (1:ℝ) ≤ n)
    have hsle : (s : ℝ) ≤ Real.sqrt n := by
      rw [hs]; exact Real.nat_sqrt_le_real_sqrt
    have hlog : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log n := by
      rw [← Real.log_rpow hn0]
      apply Real.log_le_log (by positivity)
      rw [Real.rpow_two]; nlinarith
    have hlogpos : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    push_cast
    have e1 : (2 * (s : ℝ) + 2 + 2 * (s + 1)) ≤ 8 * Real.sqrt n := by nlinarith
    have e2 : 0 ≤ Real.log ((n:ℝ) + 1) := Real.log_nonneg (by linarith)
    calc (2 * (s : ℝ) + 2 + 2 * (s + 1)) * Real.log ((n:ℝ) + 1)
        ≤ (8 * Real.sqrt n) * (2 * Real.log n) := by
          apply mul_le_mul e1 hlog e2 (by positivity)
      _ ≤ 20 * Real.sqrt n * Real.log n := by nlinarith [mul_nonneg (Real.sqrt_nonneg n) hlogpos]


end Ax1810Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_07326.main := Ax1810Proof.main_thm
