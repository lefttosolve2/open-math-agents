import OMAStatements.S_mo_221966
import Mathlib

namespace OMA.X_mo_221966
open MvPolynomial Finset OMA.S_mo_221966

def Asc {n N : ℕ} (k : ℕ) (w : Fin n → Fin N) : Prop :=
  ∀ h : k < n, w ⟨k - 1, by omega⟩ ≤ w ⟨k, h⟩

open Classical in
noncomputable def G (n N : ℕ) (T : Finset ℕ) : MvPolynomial (Fin N) ℤ :=
  ∑ w ∈ univ.filter (fun w : Fin n → Fin N => ∀ k ∈ Ioo 0 n, k ∉ T → Asc k w), ∏ i, X (w i)

lemma mono_iff {n N : ℕ} (w : Fin n → Fin N) :
    (∀ k ∈ Ioo 0 n, k ∉ (∅ : Finset ℕ) → Asc k w) ↔ Monotone w := by
  constructor
  · intro h
    have step : ∀ d i (hi : i + d < n), w ⟨i, by omega⟩ ≤ w ⟨i + d, hi⟩ := by
      intro d
      induction d with
      | zero => intro i hi; exact le_rfl
      | succ d ih =>
        intro i hi
        have h2 := h (i + d + 1) (by simp; omega) (by simp) (by omega)
        have e1 : (⟨i + d + 1 - 1, by omega⟩ : Fin n) = ⟨i + d, by omega⟩ := Fin.ext (by simp)
        have e2 : (⟨i + d + 1, by omega⟩ : Fin n) = ⟨i + (d + 1), hi⟩ := Fin.ext (by simp; omega)
        rw [e1, e2] at h2
        exact (ih i (by omega)).trans h2
    intro a b hab
    have hab' : a.val ≤ b.val := hab
    have := step (b.val - a.val) a.val (by omega)
    have e3 : (⟨a.val + (b.val - a.val), by omega⟩ : Fin n) = b := Fin.ext (by simp; omega)
    rw [e3] at this
    exact this
  · intro h k hk _ hkn
    exact h (Fin.mk_le_mk.mpr (by omega))

lemma ofFn_getElem_eq {N : ℕ} (l : List (Fin N)) (n : ℕ) (hl : l.length = n) :
    List.ofFn (fun k : Fin n => l[k.val]'(by omega)) = l := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp

lemma mono_sum (n N : ℕ) [DecidablePred (fun w : Fin n → Fin N => Monotone w)] :
    ∑ w ∈ univ.filter (fun w : Fin n → Fin N => Monotone w), ∏ i, (X (w i) : MvPolynomial (Fin N) ℤ)
      = hsymm (Fin N) ℤ n := by
  unfold hsymm
  refine Finset.sum_bij' (fun w _ => (⟨(List.ofFn w : Multiset (Fin N)), by rw [Multiset.coe_card, List.length_ofFn]⟩ : Sym (Fin N) n))
    (fun s _ => fun k => (s.1.sort (· ≤ ·))[k.val]'(by simp [Multiset.length_sort, s.2])) ?_ ?_ ?_ ?_ ?_
  · intros; exact mem_univ _
  · intro s _
    simp only [mem_filter, mem_univ, true_and]
    intro a b hab
    have hs : (s.1.sort (· ≤ ·)).SortedLE := (Multiset.pairwise_sort s.1 _).sortedLE
    exact hs.getElem_le_getElem_of_le hab
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    funext k
    have hp : (List.ofFn w).Pairwise (· ≤ ·) := (List.sortedLE_ofFn_iff.mpr hw).pairwise
    simp only [Multiset.coe_sort, List.mergeSort_eq_self _ hp]
    simp
  · intro s _
    apply Sym.ext
    show ((List.ofFn _ : List (Fin N)) : Multiset (Fin N)) = s.1
    rw [ofFn_getElem_eq _ n (by simp [Multiset.length_sort, s.2]), Multiset.sort_eq]
  · intro w _
    show _ = ((List.ofFn w : Multiset (Fin N)).map X).prod
    rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    rfl


lemma G_empty (n N : ℕ) : G n N ∅ = hsymm (Fin N) ℤ n := by
  classical
  rw [← mono_sum n N]
  unfold G
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext w
  simp only [mem_filter, mem_univ, true_and]
  exact mono_iff w

lemma nextBd_max (n : ℕ) (T : Finset ℕ) (t : ℕ) (ht : ∀ c ∈ T, c ≤ t) : nextBd n T t = n := by
  unfold nextBd
  apply le_antisymm
  · exact Finset.min'_le _ _ (mem_insert_self _ _)
  · apply Finset.le_min'
    intro y hy
    rcases mem_insert.mp hy with h | h
    · omega
    · rw [mem_filter] at h
      have := ht y h.1
      omega

lemma nextBd_split (n t b : ℕ) (T' : Finset ℕ) (hT' : ∀ c ∈ T', c < t) (hb : b < t) (htn : t < n) :
    nextBd n (insert t T') b = nextBd t T' b := by
  unfold nextBd
  apply le_antisymm
  · apply Finset.le_min'
    intro y hy
    rcases mem_insert.mp hy with h | h
    · subst h
      exact Finset.min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_insert_self _ _, hb⟩))
    · rw [mem_filter] at h
      exact Finset.min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_insert_of_mem h.1, h.2⟩))
  · apply Finset.le_min'
    intro y hy
    have htm : (insert t (T'.filter (fun c => b < c))).min' (Finset.insert_nonempty _ _) ≤ t :=
      Finset.min'_le _ _ (mem_insert_self _ _)
    rcases mem_insert.mp hy with h | h
    · omega
    · rw [mem_filter] at h
      rcases mem_insert.mp h.1 with h2 | h2
      · omega
      · exact Finset.min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨h2, h.2⟩))

lemma hProd_empty (n N : ℕ) : hProd n N ∅ = hsymm (Fin N) ℤ n := by
  unfold hProd blockLen
  rw [insert_empty, prod_singleton, nextBd_max n ∅ 0 (by simp)]
  simp

lemma hProd_split (n t N : ℕ) (T' : Finset ℕ) (hT' : ∀ c ∈ T', c < t) (ht : 0 < t) (htn : t < n) :
    hProd n N (insert t T') = hProd t N T' * hsymm (Fin N) ℤ (n - t) := by
  unfold hProd
  have hnot : t ∉ insert 0 T' := by
    intro h
    rcases mem_insert.mp h with h | h
    · omega
    · have := hT' t h; omega
  rw [Finset.insert_comm, prod_insert hnot, mul_comm]
  congr 1
  · apply prod_congr rfl
    intro b hb
    have hbt : b < t := by
      rcases mem_insert.mp hb with h | h
      · omega
      · exact hT' b h
    unfold blockLen
    rw [nextBd_split n t b T' hT' hbt htn]
  · unfold blockLen
    rw [nextBd_max n (insert t T') t (by
      intro c hc
      rcases mem_insert.mp hc with h | h
      · omega
      · have := hT' c h; omega)]

lemma append_val {α : Type*} {t m : ℕ} (u : Fin t → α) (v : Fin m → α) (j : ℕ) (h : j < t + m) :
    Fin.append u v ⟨j, h⟩ = if hj : j < t then u ⟨j, hj⟩ else v ⟨j - t, by omega⟩ := by
  split_ifs with hj
  · exact Fin.append_left u v ⟨j, hj⟩
  · rw [show (⟨j, h⟩ : Fin (t + m)) = Fin.natAdd t ⟨j - t, by omega⟩ from Fin.ext (by simp; omega),
      Fin.append_right]

lemma asc_left {N t m : ℕ} (u : Fin t → Fin N) (v : Fin m → Fin N) (k : ℕ) (hk : k < t) :
    Asc k (Fin.append u v) ↔ Asc k u := by
  constructor
  · intro H h
    have := H (by omega)
    rwa [append_val, append_val, dif_pos (by omega), dif_pos hk] at this
  · intro H h
    have := H hk
    rwa [append_val, append_val, dif_pos (by omega), dif_pos hk]

lemma asc_right {N t m : ℕ} (u : Fin t → Fin N) (v : Fin m → Fin N) (k : ℕ) (hk : t < k) :
    Asc k (Fin.append u v) ↔ Asc (k - t) v := by
  have e : ∀ (p : k - 1 - t < m) (q : k - t - 1 < m),
      (⟨k - 1 - t, p⟩ : Fin m) = ⟨k - t - 1, q⟩ := fun p q => Fin.ext (by simp; omega)
  constructor
  · intro H h
    have := H (by omega)
    rw [append_val, append_val, dif_neg (by omega), dif_neg (by omega), e _ (by omega)] at this
    exact this
  · intro H h
    have := H (by omega)
    rw [append_val, append_val, dif_neg (by omega), dif_neg (by omega), e _ (by omega)]
    exact this

lemma cond_split {N t m : ℕ} (T' : Finset ℕ) (hT' : T' ⊆ Ioo 0 t) (ht : 0 < t)
    (u : Fin t → Fin N) (v : Fin m → Fin N) :
    (∀ k ∈ Ioo 0 (t + m), k ∉ insert t T' → Asc k (Fin.append u v)) ↔
      ((∀ k ∈ Ioo 0 t, k ∉ T' → Asc k u) ∧ (∀ k ∈ Ioo 0 m, k ∉ (∅ : Finset ℕ) → Asc k v)) := by
  constructor
  · intro H
    constructor
    · intro k hk hkT
      rw [mem_Ioo] at hk
      have := H k (by rw [mem_Ioo]; omega) (by
        intro h; rcases mem_insert.mp h with h | h
        · omega
        · exact hkT h)
      exact (asc_left u v k hk.2).mp this
    · intro k hk _
      rw [mem_Ioo] at hk
      have := H (k + t) (by rw [mem_Ioo]; omega) (by
        intro h; rcases mem_insert.mp h with h | h
        · omega
        · have := hT' h; rw [mem_Ioo] at this; omega)
      have h2 := (asc_right u v (k + t) (by omega)).mp this
      simpa using h2
  · rintro ⟨H1, H2⟩ k hk hkT
    rw [mem_Ioo] at hk
    rcases lt_trichotomy k t with h | h | h
    · exact (asc_left u v k h).mpr (H1 k (by rw [mem_Ioo]; omega) (fun h' => hkT (mem_insert_of_mem h')))
    · exact absurd (mem_insert.mpr (Or.inl h)) hkT
    · exact (asc_right u v k h).mpr (H2 (k - t) (by rw [mem_Ioo]; omega) (by simp))

lemma G_split (t m N : ℕ) (T' : Finset ℕ) (hT' : T' ⊆ Ioo 0 t) (ht : 0 < t) :
    G (t + m) N (insert t T') = G t N T' * G m N ∅ := by
  classical
  unfold G
  simp only [Finset.sum_filter]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← (Fin.appendEquiv t m).sum_comp]
  apply Fintype.sum_congr
  rintro ⟨u, v⟩
  have e : (Fin.appendEquiv t m) (u, v) = Fin.append u v := rfl
  rw [e, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, cond_split T' hT' ht u v]
  split_ifs <;> simp_all

lemma G_eq (N : ℕ) : ∀ (c n : ℕ) (T : Finset ℕ), T.card = c → T ⊆ Ioo 0 n → G n N T = hProd n N T := by
  intro c
  induction c with
  | zero =>
    intro n T hc _
    rw [card_eq_zero.mp hc, G_empty, hProd_empty]
  | succ c ih =>
    intro n T hc hT
    have hne : T.Nonempty := by rw [← card_pos]; omega
    set t := T.max' hne with htdef
    have htT : t ∈ T := max'_mem T hne
    have htI := hT htT
    rw [mem_Ioo] at htI
    have hT' : T.erase t ⊆ Ioo 0 t := by
      intro x hx
      rw [mem_erase] at hx
      have h1 := le_max' T x hx.2
      have h2 := hT hx.2
      rw [mem_Ioo] at h2 ⊢
      exact ⟨h2.1, lt_of_le_of_ne h1 hx.1⟩
    have hT'' : ∀ x ∈ T.erase t, x < t := fun x hx => (mem_Ioo.mp (hT' hx)).2
    obtain ⟨m, hm⟩ : ∃ m, n = t + m := ⟨n - t, by omega⟩
    rw [← insert_erase htT, hProd_split n t N _ hT'' htI.1 htI.2, hm, G_split t m N _ hT' htI.1,
      ih t (T.erase t) (by rw [card_erase_of_mem htT]; omega) hT', G_empty]
    congr 2
    omega


lemma rib_iff (n N : ℕ) (D : Finset ℕ) (hD : D ⊆ Ioo 0 n) (w : Fin n → Fin N) :
    IsRibbonFilling n N D w ↔ (∀ k ∈ Ioo 0 n, k ∉ D → Asc k w) ∧ ∀ k ∈ D, ¬ Asc k w := by
  constructor
  · intro H
    constructor
    · intro k hk hkD hkn
      rw [mem_Ioo] at hk
      exact (H ⟨k - 1, by omega⟩ ⟨k, hkn⟩ (by show k = k - 1 + 1; omega)).2 hkD
    · intro k hkD hA
      have hk := mem_Ioo.mp (hD hkD)
      have h1 := (H ⟨k - 1, by omega⟩ ⟨k, hk.2⟩ (by show k = k - 1 + 1; omega)).1 hkD
      exact absurd (hA hk.2) (not_le.mpr h1)
  · rintro ⟨h1, h2⟩ i k hik
    have ei : (⟨k.val - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
    constructor
    · intro hkD
      have := h2 k.val hkD
      unfold Asc at this
      push Not at this
      obtain ⟨_, h3⟩ := this
      rw [ei] at h3
      exact h3
    · intro hkD
      have := h1 k.val (by rw [mem_Ioo]; omega) hkD k.isLt
      rw [ei] at this
      exact this

open Classical in
lemma ie (n N : ℕ) (D : Finset ℕ) (hD : D ⊆ Ioo 0 n) (w : Fin n → Fin N)
    (P : MvPolynomial (Fin N) ℤ) :
    (if IsRibbonFilling n N D w then P else 0) =
      ∑ T ∈ D.powerset, (-1) ^ (D \ T).card *
        (if (∀ k ∈ Ioo 0 n, k ∉ T → Asc k w) then P else 0) := by
  by_cases hO : ∀ k ∈ Ioo 0 n, k ∉ D → Asc k w
  · have hR : IsRibbonFilling n N D w ↔ ∀ k ∈ D, ¬ Asc k w := by
      rw [rib_iff n N D hD]; exact ⟨fun h => h.2, fun h => ⟨hO, h⟩⟩
    have key : ∏ k ∈ D, ((1 : MvPolynomial (Fin N) ℤ) + -(if Asc k w then 1 else 0)) =
        ∑ T ∈ D.powerset, (-1) ^ (D \ T).card * ∏ k ∈ D \ T, (if Asc k w then 1 else 0) := by
      rw [prod_add]
      apply sum_congr rfl
      intro T _
      rw [prod_const_one, one_mul, prod_neg]
    have l1 : ∏ k ∈ D, ((1 : MvPolynomial (Fin N) ℤ) + -(if Asc k w then 1 else 0)) =
        if ∀ k ∈ D, ¬ Asc k w then 1 else 0 := by
      rw [← prod_boole]
      apply prod_congr rfl
      intro k _
      split_ifs <;> simp
    have lhs : (if IsRibbonFilling n N D w then P else 0) =
        (if ∀ k ∈ D, ¬ Asc k w then 1 else 0) * P := by
      by_cases hr : IsRibbonFilling n N D w
      · rw [if_pos hr, if_pos (hR.mp hr), one_mul]
      · rw [if_neg hr, if_neg (fun h => hr (hR.mpr h)), zero_mul]
    rw [lhs, ← l1, key, sum_mul]
    apply sum_congr rfl
    intro T hT
    rw [mem_powerset] at hT
    have hC : (∀ k ∈ Ioo 0 n, k ∉ T → Asc k w) ↔ ∀ k ∈ D \ T, Asc k w := by
      constructor
      · intro h k hk
        rw [mem_sdiff] at hk
        exact h k (hD hk.1) hk.2
      · intro h k hk hkT
        by_cases hkD : k ∈ D
        · exact h k (mem_sdiff.mpr ⟨hkD, hkT⟩)
        · exact hO k hk hkD
    rw [prod_boole, mul_assoc]
    congr 1
    by_cases hc : ∀ k ∈ D \ T, Asc k w
    · rw [if_pos hc, if_pos (hC.mpr hc), one_mul]
    · rw [if_neg hc, if_neg (fun h => hc (hC.mp h)), zero_mul]
  · rw [if_neg (fun h => hO ((rib_iff n N D hD w).mp h).1)]
    symm
    apply sum_eq_zero
    intro T hT
    rw [mem_powerset] at hT
    rw [if_neg, mul_zero]
    intro hc
    apply hO
    intro k hk hkD
    exact hc k hk (fun h => hkD (hT h))

end OMA.X_mo_221966

theorem OMA.solution : type_of% @OMA.S_mo_221966.main := by
  intro n N D hD
  unfold OMA.S_mo_221966.ribbon
  rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun w _ => OMA.X_mo_221966.ie n N D hD w (∏ i, MvPolynomial.X (w i)))]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T hT
  rw [← Finset.mul_sum, ← OMA.X_mo_221966.G_eq N _ n T rfl
    (subset_trans (Finset.mem_powerset.mp hT) hD)]
  unfold OMA.X_mo_221966.G
  rw [Finset.sum_filter]
