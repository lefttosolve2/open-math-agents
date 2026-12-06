import FormalConjectures.ErdosProblems.«346»

section
open Finset Erdos346 Erdos346.erdos_346.variants

private def Sm (k t n : ℕ) : Prop := ∃ S ⊆ Ico k t, ∑ i ∈ S, f i = n
private def Tl (k n : ℕ) : Prop := ∃ t, Sm k t n
private def tt (k t : ℕ) : ℕ := ∑ i ∈ Ico k t, f i
private def Nr (A : ℕ → Prop) (w x : ℕ) : Prop := ∃ y, A y ∧ y ≤ x ∧ x ≤ y + w

private lemma flt {a b : ℕ} (ha : 4 ≤ a) (hab : a < b) : f a < f b := by
  have h := f_strictMono (show a - 4 < b - 4 by omega)
  change f (4 + (a - 4)) < f (4 + (b - 4)) at h
  rwa [show 4 + (a - 4) = a by omega, show 4 + (b - 4) = b by omega] at h

private lemma fle {a b : ℕ} (ha : 4 ≤ a) (hab : a ≤ b) : f a ≤ f b :=
  (lt_or_eq_of_le hab).elim (fun h => (flt ha h).le) fun h => h ▸ le_rfl

private lemma lrg (n : ℕ) (hn : 4 ≤ n) : n - 4 ≤ f n := by
  have g (m : ℕ) : m ≤ f (4 + m) := by induction m with | zero => omega | succ m ih => have := flt (a := 4 + m) (b := 4 + (m + 1)) (by omega) (by omega); omega
  simpa [show 4 + (n - 4) = n by omega] using g (n - 4)

private lemma sbd m (hm : 1 ≤ m) : f (m + 2) ≤ f (m + 1) + f m + 1 ∧ f m + f (m + 1) ≤ f (m + 2) + 1 := by
  have h := f_add_two m hm; split_ifs at h <;> omega

private lemma teq k t (hk : 1 ≤ k) (ht : k ≤ t) :
    tt k t + f (k + 1) + (if Even t then 1 else 0) = f (t + 1) + (if Even k then 1 else 0) := by
  have hs : tt k t + ∑ i ∈ range k, f i = ∑ i ∈ range t, f i := by
    have hdiff : range t \ range k = Ico k t := by ext i; simp [mem_Ico]; omega
    simpa [tt, hdiff] using sum_sdiff (f := f) fun i hi => mem_range.2 ((mem_range.1 hi).trans_le ht)
  have := sum_range_f k hk; have := sum_range_f t (hk.trans ht); omega

private lemma tbd k t (hk : 1 ≤ k) (ht : k ≤ t) : f (t + 1) ≤ tt k t + f (k + 1) + 1 ∧ tt k t ≤ f (t + 1) + 1 := by
  have h := teq k t hk ht; split_ifs at h <;> omega

private lemma sM {k k' t t' n : ℕ} (hk : k' ≤ k) (ht : t ≤ t') (h : Sm k t n) : Sm k' t' n :=
  let ⟨S, hS, hn⟩ := h; ⟨S, fun i hi => let ⟨a, b⟩ := mem_Ico.1 (hS hi); mem_Ico.2 ⟨hk.trans a, b.trans_le ht⟩, hn⟩

private lemma sA {k t n : ℕ} (hkt : k ≤ t) (h : Sm k t n) : Sm k (t + 1) (n + f t) :=
  let ⟨S, hS, hn⟩ := h; ⟨insert t S, by rw [Nat.Ico_succ_right_eq_insert_Ico hkt]; exact insert_subset_insert t hS,
    by rw [sum_insert fun ht => (mem_Ico.1 (hS ht)).2.false, hn, Nat.add_comm]⟩

private lemma s1 k t (hkt : k ≤ t) : Sm k (t + 1) (f t) := by simpa using sA hkt (⟨∅, empty_subset _, by simp⟩ : Sm k t 0)

private lemma sB {k t n : ℕ} (hk : 4 ≤ k) (ht : k ≤ t) (hn : n < f t) (h : Tl k n) : Sm k t n := by
  obtain ⟨u, S, hS, hs⟩ := h
  refine ⟨S, fun i hi => mem_Ico.2 ⟨(mem_Ico.1 (hS hi)).1, ?_⟩, hs⟩
  by_contra! hti; have : f i ≤ n := hs ▸ single_le_sum (fun j _ => Nat.zero_le (f j)) hi; have := fle (hk.trans ht) hti; omega

private lemma bnd k (hk : 4 ≤ k) : ∃ w, ∀ x, Nr (Tl k) w x := by
  have tge t (ht : k + 4 + f (k + 1) ≤ t) : f t ≤ tt k t := by
    have h1 := (tbd k t (by omega) (by omega)).1; have h2 := (sbd (t - 1) (by omega)).2; have := lrg (t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega, show t - 1 + 2 = t + 1 by omega] at h2; omega
  let T := k + 4 + f (k + 1); let w := tt k T
  refine ⟨w, fun x => ?_⟩
  have aux (j : ℕ) : ∀ x ≤ tt k (T + j), Nr (Sm k (T + j)) w x := by
    induction j with
    | zero => exact fun y hy => ⟨0, ⟨∅, empty_subset _, by simp⟩, Nat.zero_le _, by simpa [w] using hy⟩
    | succ j ih =>
      intro y hy; let t := T + j; have hkt : k ≤ t := by dsimp [t, T]; omega
      by_cases hb : y ≤ tt k t
      · obtain ⟨z, hz, h1, h2⟩ := ih y hb; exact ⟨z, sM le_rfl (Nat.le_succ _) hz, h1, h2⟩
      · have hft := tge t (by dsimp [t, T]; omega)
        have hta : tt k (t + 1) = f t + tt k t := by unfold tt; rw [Nat.Ico_succ_right_eq_insert_Ico hkt, sum_insert (by simp)]
        obtain ⟨z, hz, h1, h2⟩ := ih (y - f t) (by change y ≤ tt k (t + 1) at hy; dsimp [t] at hta hy ⊢; omega)
        exact ⟨z + f t, sA hkt hz, by omega, by omega⟩
  obtain ⟨y, hy, h1, h2⟩ := aux x x ((show x ≤ T + x - 4 by dsimp [T]; omega).trans ((lrg (T + x) (by dsimp [T]; omega)).trans (tge (T + x) (by dsimp [T]; omega))))
  exact ⟨y, ⟨_, hy⟩, h1, h2⟩

private lemma exA k t m x (hkt : k + 2 * m ≤ t) (ht : 1 + 2 * m ≤ t) (hx : Sm k (t - 2 * m + 1) x) :
    ∃ y, Tl k y ∧ y + f (t - 2 * m) + (if Even t then 0 else m) = x + f t + (if Even t then m else 0) := by
  have exp b (hb : 1 ≤ b) (hkb : k ≤ b) (hx' : Sm k (b + 1) x) m :
      ∃ y, Sm k (b + 2 * m + 1) y ∧ y + f b + (if Even b then 0 else m) = x + f (b + 2 * m) + (if Even b then m else 0) := by
    induction m with
    | zero => exact ⟨x, by simpa using hx', by simp⟩
    | succ m ih =>
      obtain ⟨y, hy, heq⟩ := ih; have h := f_add_two (b + 2 * m) (by omega)
      simp only [show Even (b + 2 * m) ↔ Even b by simp [Nat.even_add]] at h
      refine ⟨y + f (b + 2 * m + 1), sM le_rfl (by omega) (sA (t := b + 2 * m + 1) (by omega) hy), ?_⟩
      rw [show b + 2 * (m + 1) = b + 2 * m + 2 by omega]
      by_cases he : Even b <;> simp only [he, if_true, if_false] at h heq ⊢ <;> omega
  let b := t - 2 * m; have hbt : b + 2 * m = t := by dsimp [b]; omega
  have hpar : Even b ↔ Even t := by conv_rhs => rw [← hbt]; simp [Nat.even_add]
  obtain ⟨y, hy, heq⟩ := exp b (by dsimp [b]; omega) (by dsimp [b]; omega) hx m
  simp only [hbt, hpar] at heq; exact ⟨y, ⟨_, hy⟩, heq⟩

private lemma nT k r (hk : 4 ≤ k) : ∃ N, ∀ t ≥ N, ∀ x, x ≤ f t + r → f t ≤ x + r → Tl k x := by
  let K := 2 * (k + r + 4); have hK : k ≤ K := by dsimp [K]; omega
  have hl := lrg K (by omega); have hl' := lrg (K + 1) (by omega)
  have hKr : r ≤ f K := (show r ≤ K - 4 by dsimp [K]; omega).trans hl
  have hKr' : r ≤ f (K + 1) - 1 := by dsimp [K] at *; omega
  let D := f (K + 1) - 1; let N := K + 2 + 2 * (D + f K + r)
  refine ⟨N, fun t ht x hx1 hx2 => ?_⟩
  by_cases he : Even t
  · by_cases hp : f t ≤ x
    · let m := x - f t
      obtain ⟨y, hy, heq⟩ := exA k t m (f (t - 2 * m)) (by dsimp [m, N] at *; omega) (by dsimp [m, N] at *; omega) (s1 k _ (by dsimp [m, N] at *; omega))
      rw [if_pos he, if_pos he] at heq; rwa [show x = y by dsimp [m] at *; omega]
    · let m := D - (f t - x); let b := t - 2 * m
      have hmt : K + 2 + 2 * m ≤ t := by dsimp [m, N] at *; omega
      have hbe : Even b := by rw [← show b + 2 * m = t by dsimp [b]; omega] at he; simpa [Nat.even_add] using he
      have hodd : ¬ Even (b - 1) := by have h := Nat.even_add_one (n := b - 1); rw [show b - 1 + 1 = b by dsimp [b]; omega] at h; exact h.1 hbe
      have htot := teq K (b - 1) (by omega) (by dsimp [b]; omega)
      rw [if_neg hodd, if_pos (even_two_mul _), show b - 1 + 1 = b by dsimp [b]; omega] at htot
      obtain ⟨y, hy, heq⟩ := exA k t m (tt K (b - 1)) (by omega) (by omega) (sM hK (by omega) ⟨Ico K (b - 1), Subset.rfl, rfl⟩)
      rw [if_pos he, if_pos he] at heq; change y + f b = tt K (b - 1) + f t + m at heq; rwa [show x = y by dsimp [m, D] at *; omega]
  · by_cases hn : x ≤ f t
    · let m := f t - x
      obtain ⟨y, hy, heq⟩ := exA k t m (f (t - 2 * m)) (by dsimp [m, N] at *; omega) (by dsimp [m, N] at *; omega) (s1 k _ (by dsimp [m, N] at *; omega))
      rw [if_neg he, if_neg he] at heq; rwa [show x = y by dsimp [m] at *; omega]
    · let m := f K - (x - f t); let b := t - 2 * m
      have hmt : K + 2 + 2 * m ≤ t := by dsimp [m, N] at *; omega
      obtain ⟨y, hy, heq⟩ := exA k t m (f K + f b) (by omega) (by omega) (sA (by omega) (sM le_rfl (by omega) (s1 k K hK)))
      rw [if_neg he, if_neg he] at heq; change y + f b + m = f K + f b + f t + 0 at heq; rwa [show x = y by dsimp [m] at *; omega]

private lemma imp k C w (hk : 4 ≤ k) (h : ∀ n ≥ C, Nr (Tl k) (w + 1) n) : ∃ C', ∀ n ≥ C', Nr (Tl k) w n := by
  let r := C + f (k + 1) + 4; obtain ⟨N, hN⟩ := nT k r hk; let T := N + k + w + 12
  refine ⟨f (T + 2), fun x hx => ?_⟩
  have hex : ∃ j, x < f (T + 2 + j + 1) := ⟨x + 4, by have := lrg (T + 2 + (x + 4) + 1) (by omega); omega⟩
  let m := T + 2 + Nat.find hex; have hm : T + 2 ≤ m := by dsimp [m]; omega
  have hmx' : x < f (m + 1) := Nat.find_spec hex
  have hmx : f m ≤ x := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · simpa [m, h0] using hx
    · have hh := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rw [show T + 2 + (Nat.find hex - 1) + 1 = m by dsimp [m]; omega] at hh; exact Nat.le_of_not_gt hh
  by_cases hl : x ≤ f m + r
  · exact ⟨x, hN m (by dsimp [T] at hm; omega) x hl (by omega), le_rfl, by omega⟩
  by_cases hr : f (m + 1) ≤ x + r
  · exact ⟨x, hN (m + 1) (by dsimp [T] at hm; omega) x (by omega) hr, le_rfl, by omega⟩
  let t := m - 2; have ht : k ≤ t := by dsimp [t, T] at *; omega
  have htm : t + 2 = m := by dsimp [t, T] at *; omega
  have hg : tt k t + (w + 1) < 2 * f t := by
    have h1 := (tbd k t (by omega) ht).2; have h2 := (sbd (t - 1) (by omega)).1; have h3 := (sbd (t - 2) (by dsimp [t, T] at *; omega)).2; have := lrg (t - 2) (by dsimp [t, T] at *; omega)
    rw [show t - 1 + 2 = t + 1 by omega, show t - 1 + 1 = t by omega] at h2
    rw [show t - 2 + 1 = t - 1 by omega, show t - 2 + 2 = t by omega] at h3; dsimp [t, T] at *; omega
  have hsh : ∃ u ≤ f m, f m ≤ u + 1 ∧ ∀ y, Sm k t y → Tl k (y + u) ∧ Tl k (y + u + 1) := by
    have hf := f_add_two t (by omega)
    have sh y (hy : Sm k t y) : Tl k (y + f (t + 2)) ∧ Tl k (y + (f t + f (t + 1))) :=
      ⟨⟨_, sA (by omega) (sM le_rfl (by omega) hy)⟩, ⟨_, by simpa only [Nat.add_assoc] using sA (show k ≤ t + 1 by omega) (sA ht hy)⟩⟩
    rw [htm] at hf sh
    by_cases he : Even t
    · simp only [he, if_true, add_zero] at hf
      exact ⟨f m, le_rfl, by omega, fun y hy => ⟨(sh y hy).1, by rw [show y + f m + 1 = y + (f t + f (t + 1)) by omega]; exact (sh y hy).2⟩⟩
    · simp only [he, if_false, add_zero] at hf
      exact ⟨f t + f (t + 1), by omega, by omega, fun y hy => ⟨(sh y hy).2, by rw [show y + (f t + f (t + 1)) + 1 = y + f m by omega]; exact (sh y hy).1⟩⟩
  obtain ⟨u, hu1, hu2, hu⟩ := hsh; let z := x - u; have hz : C ≤ z := by dsimp [z, r] at *; omega
  have hz' : z + C ≤ tt k t := by
    have h1 := (tbd k t (by omega) ht).1; have h2 := (sbd (t + 1) (by omega)).1
    rw [show t + 1 + 2 = m + 1 by omega, show t + 1 + 1 = m by omega] at h2; dsimp [z, r] at *; omega
  have hfn : Nr (Sm k t) (w + 1) z := by
    by_cases hb : z < f t
    · obtain ⟨y, hy, h1, h2⟩ := h z hz; exact ⟨y, sB hk ht (by omega) hy, h1, h2⟩
    · let z' := tt k t - z + (w + 1); obtain ⟨y, hy, h1, h2⟩ := h z' (by dsimp [z']; omega)
      obtain ⟨S, hS, rfl⟩ := sB hk ht (show y < f t by dsimp [z'] at *; omega) hy
      have hle : ∑ i ∈ S, f i ≤ tt k t := sum_le_sum_of_subset hS
      exact ⟨tt k t - ∑ i ∈ S, f i, ⟨Ico k t \ S, sdiff_subset, by have := sum_sdiff (f := f) hS; unfold tt; omega⟩, by dsimp [z'] at *; omega, by dsimp [z'] at *; omega⟩
  obtain ⟨y, hy, h1, h2⟩ := hfn; have hp := hu y hy
  by_cases hxy : x = y + u
  · exact ⟨y + u, hp.1, by omega, by omega⟩
  · exact ⟨y + u + 1, hp.2, by dsimp [z] at *; omega, by dsimp [z] at *; omega⟩

theorem OMA.solution : type_of% @Erdos346.erdos_346.variants.f_isAddStronglyCompleteNatSeq := fun k => by
  let K := max k 4; have hK : 4 ≤ K := le_max_right _ _; obtain ⟨w, hw⟩ := bnd K hK
  have cl w (h : ∃ C, ∀ n ≥ C, Nr (Tl K) w n) : ∃ C, ∀ n ≥ C, Tl K n := by
    induction w with
    | zero => obtain ⟨C, hC⟩ := h; exact ⟨C, fun n hn => by obtain ⟨y, hy, h1, h2⟩ := hC n hn; rwa [show n = y by omega]⟩
    | succ w ih => obtain ⟨C, hC⟩ := h; exact ih (imp K C w hK hC)
  obtain ⟨C, hC⟩ := cl w ⟨0, fun n _ => hw n⟩
  refine Filter.eventually_atTop.2 ⟨C, fun x hx => ?_⟩
  obtain ⟨t, S, hS, hs⟩ := hC x hx
  refine ⟨S.image f, fun y hy => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy; have : k ≤ i := (le_max_left _ _).trans (mem_Ico.1 (hS hi)).1
    exact ⟨i - k, by change f (k + (i - k)) = f i; rw [show k + (i - k) = i by omega]⟩, ?_⟩
  rw [sum_image fun i hi j hj heq => by
    have hi4 := hK.trans (mem_Ico.1 (hS hi)).1; have hj4 := hK.trans (mem_Ico.1 (hS hj)).1
    rcases lt_trichotomy i j with h | h | h
    · exact ((flt hi4 h).ne heq).elim
    · exact h
    · exact ((flt hj4 h).ne heq.symm).elim]
  exact hs.symm

end
