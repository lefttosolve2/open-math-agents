import OMAStatements.S_oeis_a007052

namespace A007052Sol
open Finset
open OMA.S_oeis_a007052 (covered proper)

def uv : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n+1 => (3 * (uv n).1 + (uv n).2, (uv n).1 + (uv n).2)

def zz : ℕ → ℕ
  | 0 => 1
  | n+1 => zz n + (uv n).1 + (uv n).2

theorem zz_add (n : ℕ) : zz n + (uv n).2 = (uv n).1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [zz, uv]; omega

theorem seq_eq (n : ℕ) : OMA.S_oeis_a007052.sequence n = (uv n).1 ∧
    OMA.S_oeis_a007052.sequence (n+1) = (uv (n+1)).1 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [OMA.S_oeis_a007052.sequence, ih.1, ih.2]
    simp only [uv]
    omega

def rr (x y : ℕ) : Prop := x ≤ y + 1

def GF (H : Finset ℕ) (l : List ℕ) : Prop :=
  List.Pairwise rr l ∧ (∀ x ∈ H, ∀ y ∈ l, x ≤ y + 1) ∧ ∃ b, ∀ j, (j ∈ H ∨ j ∈ l) ↔ j < b

def TT (H : Finset ℕ) (L : ℕ) := {l : List ℕ // l.length = L ∧ GF H l}

theorem GF_cons (H : Finset ℕ) (x : ℕ) (l : List ℕ) :
    GF H (x :: l) ↔ (∀ h ∈ H, h ≤ x + 1) ∧ GF (insert x H) l := by
  unfold GF
  simp only [List.pairwise_cons, List.mem_cons, Finset.mem_insert]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, b, hb⟩
    refine ⟨fun h hh => h3 h hh x (Or.inl rfl), h2, ?_, b, fun j => ?_⟩
    · rintro z (rfl | hz) y hy
      · exact h1 y hy
      · exact h3 z hz y (Or.inr hy)
    · rw [← hb j]; tauto
  · rintro ⟨h0, h2, h3, b, hb⟩
    refine ⟨⟨fun y hy => h3 x (Or.inl rfl) y hy, h2⟩, ?_, b, fun j => ?_⟩
    · rintro z hz y (rfl | hy)
      · exact h0 z hz
      · exact h3 z (Or.inr hz) y hy
    · rw [← hb j]; tauto

theorem dead (H : Finset ℕ) (l : List ℕ) (hg : GF H l) (y j : ℕ) (hy : y ∈ H)
    (hj : j + 2 ≤ y) : j ∈ H := by
  obtain ⟨_, h2, b, hb⟩ := hg
  have hyb : y < b := (hb y).1 (Or.inl hy)
  rcases (hb j).2 (by omega) with h | h
  · exact h
  · have := h2 y hy j h
    omega

theorem card_succ (H : Finset ℕ) (L : ℕ) (S : Finset ℕ)
    (hS1 : ∀ x ∈ S, ∀ h ∈ H, h ≤ x + 1)
    (hS2 : ∀ x (l : List ℕ), (∀ h ∈ H, h ≤ x + 1) → GF (insert x H) l → x ∈ S)
    (hfin : ∀ x ∈ S, Finite (TT (insert x H) L)) :
    Finite (TT H (L+1)) ∧ Nat.card (TT H (L+1)) = ∑ x ∈ S, Nat.card (TT (insert x H) L) := by
  haveI : ∀ x : S, Finite (TT (insert x.1 H) L) := fun x => hfin x.1 x.2
  haveI : Finite (Σ x : S, TT (insert x.1 H) L) := by
    letI := fun x : S => Fintype.ofFinite (TT (insert x.1 H) L)
    exact Finite.of_fintype _
  let φ : (Σ x : S, TT (insert x.1 H) L) → TT H (L+1) := fun p =>
    ⟨p.1.1 :: p.2.1, by simp [p.2.2.1], (GF_cons H p.1.1 p.2.1).2 ⟨hS1 p.1.1 p.1.2, p.2.2.2⟩⟩
  have hinj : Function.Injective φ := by
    rintro ⟨⟨x, hx⟩, ⟨l, hl⟩⟩ ⟨⟨x', hx'⟩, ⟨l', hl'⟩⟩ h
    simp only [φ] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  have hsurj : Function.Surjective φ := by
    rintro ⟨l0, hl0, hg0⟩
    cases l0 with
    | nil => simp at hl0
    | cons x l =>
      obtain ⟨hc, hg⟩ := (GF_cons H x l).1 hg0
      exact ⟨⟨⟨x, hS2 x l hc hg⟩, ⟨l, by simpa using hl0, hg⟩⟩, rfl⟩
  refine ⟨Finite.of_surjective φ hsurj, ?_⟩
  rw [← Nat.card_eq_of_bijective φ ⟨hinj, hsurj⟩, Nat.card_sigma]
  exact Finset.sum_coe_sort S (fun x => Nat.card (TT (insert x H) L))

theorem T0_sub (H : Finset ℕ) : Subsingleton (TT H 0) := ⟨by
  rintro ⟨l, hl, _⟩ ⟨l', hl', _⟩
  apply Subtype.ext
  show l = l'
  rw [List.eq_nil_of_length_eq_zero hl, List.eq_nil_of_length_eq_zero hl']⟩

theorem T0_one (H : Finset ℕ) (b : ℕ) (hb : ∀ j, j ∈ H ↔ j < b) :
    Finite (TT H 0) ∧ Nat.card (TT H 0) = 1 := by
  haveI := T0_sub H
  haveI : Nonempty (TT H 0) := ⟨⟨[], rfl, List.Pairwise.nil, by simp, b, by simpa using hb⟩⟩
  exact ⟨inferInstance, Nat.card_unique⟩

theorem T0_zero (H : Finset ℕ) (hH : ∀ b, ¬ ∀ j, j ∈ H ↔ j < b) :
    Finite (TT H 0) ∧ Nat.card (TT H 0) = 0 := by
  haveI : IsEmpty (TT H 0) := ⟨by
    rintro ⟨l, hl, _, _, b, hb⟩
    cases l with
    | nil => exact hH b (by simpa using hb)
    | cons _ _ => simp at hl⟩
  exact ⟨inferInstance, Nat.card_of_isEmpty⟩

theorem main_ind (L : ℕ) :
    (Finite (TT (range 1) L) ∧ Nat.card (TT (range 1) L) = zz L) ∧
    (∀ M, Finite (TT (range (M+2)) L) ∧ Nat.card (TT (range (M+2)) L) = (uv L).1) ∧
    (∀ K, Finite (TT (insert (K+1) (range K)) L) ∧
      Nat.card (TT (insert (K+1) (range K)) L) = (uv L).2) := by
  induction L with
  | zero =>
    refine ⟨T0_one _ 1 (by simp), fun M => T0_one _ (M+2) (by simp), fun K => T0_zero _ ?_⟩
    intro b hb
    have h1 := (hb (K+1)).1 (by simp)
    have h2 := (hb K).2 (by omega)
    simp at h2
  | succ L ih =>
    obtain ⟨⟨hzf, hzc⟩, hF, hG⟩ := ih
    refine ⟨?_, fun M => ?_, fun K => ?_⟩
    · have e0 : insert 0 (range 1) = range 1 := by ext j; simp <;> omega
      have e1 : insert 1 (range 1) = range (0+2) := by ext j; simp <;> omega
      have e2 : insert 2 (range 1) = insert (1+1) (range 1) := rfl
      have hres := card_succ (range 1) L {0, 1, 2} (by simp) 
          (by
            intro x l _ hg
            by_contra hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            have := dead _ l hg x 1 (by simp) (by omega)
            simp at this; omega
          ) (by
            intro x hx
            simp at hx
            rcases hx with rfl | rfl | rfl
            · rw [e0]; exact hzf
            · rw [e1]; exact (hF 0).1
            · rw [e2]; exact (hG 1).1
          )
      obtain ⟨hf, hc⟩ := hres
      refine ⟨hf, ?_⟩
      rw [hc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
        e0, e1, e2, hzc, (hF 0).2, (hG 1).2]
      simp only [zz]; omega
    · have e0 : insert M (range (M+2)) = range (M+2) := by ext j; simp <;> omega
      have e1 : insert (M+1) (range (M+2)) = range (M+2) := by ext j; simp <;> omega
      have e2 : insert (M+2) (range (M+2)) = range (M+1+2) := by ext j; simp <;> omega
      have e3 : insert (M+3) (range (M+2)) = insert (M+2+1) (range (M+2)) := rfl
      have hres := card_succ (range (M+2)) L {M, M+1, M+2, M+3}
        (by intro x hx h hh; simp at hx hh; omega) 
          (by
            intro x l hcr hg
            have hx1 := hcr (M+1) (by simp)
            by_contra hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            have := dead _ l hg x (M+2) (by simp) (by omega)
            simp at this; omega
          ) (by
            intro x hx
            simp at hx
            rcases hx with rfl | rfl | rfl | rfl
            · rw [e0]; exact (hF x).1
            · rw [e1]; exact (hF M).1
            · rw [e2]; exact (hF (M+1)).1
            · rw [e3]; exact (hG (M+2)).1
          )
      obtain ⟨hf, hc⟩ := hres
      refine ⟨hf, ?_⟩
      rw [hc, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_singleton,
        e0, e1, e2, e3, (hF M).2, (hF (M+1)).2, (hG (M+2)).2]
      simp only [uv]; omega
    · have e0 : insert K (insert (K+1) (range K)) = range (K+2) := by ext j; simp <;> omega
      have e1 : insert (K+1) (insert (K+1) (range K)) = insert (K+1) (range K) := by
        ext j; simp
      have hres := card_succ (insert (K+1) (range K)) L {K, K+1}
        (by intro x hx h hh; simp at hx hh; omega) 
          (by
            intro x l hcr hg
            have hx1 := hcr (K+1) (by simp)
            by_contra hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            have := dead _ l hg x K (by simp) (by omega)
            simp at this; omega
          ) (by
            intro x hx
            simp at hx
            rcases hx with rfl | rfl
            · rw [e0]; exact (hF x).1
            · rw [e1]; exact (hG K).1
          )
      obtain ⟨hf, hc⟩ := hres
      refine ⟨hf, ?_⟩
      rw [hc, Finset.sum_insert (by simp), Finset.sum_singleton,
        e0, e1, (hF K).2, (hG K).2]
      simp only [uv]

theorem pred_iff (L : ℕ) (f : Fin L → ℕ) :
    ((∃ b : ℕ, ∀ j : ℕ, (∃ i, f i = j) ↔ j < b) ∧ ∀ i j, f i + 1 < f j → i < j) ↔
    GF (range 0) (List.ofFn f) := by
  constructor
  · rintro ⟨⟨b, hb⟩, hord⟩
    refine ⟨List.pairwise_ofFn.2 (fun i j hij => ?_), by simp, b, fun j => ?_⟩
    · show f i ≤ f j + 1
      by_contra h
      have := hord j i (by omega)
      exact absurd hij (not_lt.2 (le_of_lt this))
    · rw [← hb j]; simp [List.mem_ofFn]
  · rintro ⟨hp, _, b, hb⟩
    refine ⟨⟨b, fun j => ?_⟩, fun i j hij => ?_⟩
    · rw [← hb j]; simp [List.mem_ofFn]
    · have hp' := List.pairwise_ofFn.1 hp
      by_contra h
      rcases lt_or_eq_of_le (not_lt.1 h) with h' | h'
      · have := hp' h'
        simp only [rr] at this
        omega
      · subst h'; omega

theorem restricted_card (n : ℕ) :
    Nat.card (OMA.S_oeis_a007052.restricted n) = Nat.card (TT (range 0) (n+1)) := by
  refine Nat.card_eq_of_bijective
    (fun f => ⟨List.ofFn f.1, List.length_ofFn, (pred_iff _ f.1).1 f.2⟩) ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩ ⟨g, hg⟩ h
    have h2 := congrArg Subtype.val h
    simp only [List.ofFn_inj] at h2
    subst h2; rfl
  · rintro ⟨l, hl, hg⟩
    have key : List.ofFn (fun i => l.get (Fin.cast hl.symm i)) = l :=
      (List.ofFn_congr hl l.get).symm.trans (List.ofFn_get l)
    refine ⟨⟨fun i => l.get (Fin.cast hl.symm i), (pred_iff _ _).2 ?_⟩, ?_⟩
    · rw [key]; exact hg
    · apply Subtype.ext; exact key

theorem restricted_eq (n : ℕ) :
    Nat.card (OMA.S_oeis_a007052.restricted n) = (uv n).1 := by
  rw [restricted_card]
  obtain ⟨⟨hzf, hzc⟩, hF, hG⟩ := main_ind n
  have e0 : insert 0 (range 0) = range 1 := by ext j; simp
  have e1 : insert 1 (range 0) = insert (0+1) (range 0) := rfl
  have hres := card_succ (range 0) n {0, 1} (by simp) 
      (by
        intro x l _ hg
        by_contra hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        have := dead _ l hg x 0 (by simp) (by omega)
        simp at this; omega
      ) (by
        intro x hx
        simp at hx
        rcases hx with rfl | rfl
        · rw [e0]; exact hzf
        · rw [e1]; exact (hG 0).1
      )
  obtain ⟨_, hc⟩ := hres
  rw [hc, Finset.sum_insert (by simp), Finset.sum_singleton, e0, e1, hzc, (hG 0).2]
  exact zz_add n

theorem v_sum (m : ℕ) : (uv m).2 = ∑ i ∈ range m, (uv i).1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; simp only [uv]; omega

theorem u_sum (m : ℕ) : 1 + ∑ i ∈ range m, (m - i + 1) * (uv i).1 = (uv m).1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 : ∑ i ∈ range m, (m + 1 - i + 1) * (uv i).1 =
        ∑ i ∈ range m, ((m - i + 1) * (uv i).1 + (uv i).1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have : m + 1 - i + 1 = (m - i + 1) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    rw [h1, Finset.sum_add_distrib, ← v_sum]
    have h2 : m + 1 - m + 1 = 2 := by omega
    rw [h2]
    simp only [uv]
    omega

def CC (a m : ℕ) := {w : List (Finset ℕ) // proper w ∧ covered w = Icc a (a+m)}

theorem cov_cons (b : Finset ℕ) (w : List (Finset ℕ)) :
    covered (b :: w) = b ∪ covered w := rfl

theorem cov_nil : covered [] = ∅ := rfl

theorem proper_cons (b : Finset ℕ) (w : List (Finset ℕ)) :
    proper (b :: w) ↔ b.Nonempty ∧ Disjoint b (covered w) ∧
      (∃ a m : ℕ, covered (b :: w) = Icc a (a+m)) ∧ proper w := Iff.rfl

theorem build_ok (a m m' o : ℕ) (hm : m' < m) (ho : o < m - m' + 1) (w : List (Finset ℕ))
    (hw : proper w ∧ covered w = Icc (a+o) (a+o+m')) :
    proper ((Icc a (a+m) \ covered w) :: w) ∧
      covered ((Icc a (a+m) \ covered w) :: w) = Icc a (a+m) := by
  have hsub : covered w ⊆ Icc a (a+m) := by
    rw [hw.2]; exact Finset.Icc_subset_Icc (by omega) (by omega)
  have hcov : covered ((Icc a (a+m) \ covered w) :: w) = Icc a (a+m) := by
    rw [cov_cons]; exact Finset.sdiff_union_of_subset hsub
  refine ⟨(proper_cons _ _).2 ⟨?_, Finset.sdiff_disjoint, ⟨a, m, hcov⟩, hw.1⟩, hcov⟩
  rw [hw.2]
  rcases Nat.eq_zero_or_pos o with h | h
  · exact ⟨a+m, by simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega⟩
  · exact ⟨a, by simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega⟩

theorem single_ok (a m : ℕ) : proper [Icc a (a+m)] ∧ covered [Icc a (a+m)] = Icc a (a+m) := by
  have hc : covered [Icc a (a+m)] = Icc a (a+m) := by
    rw [cov_cons, cov_nil, Finset.union_empty]
  refine ⟨(proper_cons _ _).2 ⟨Finset.nonempty_Icc.2 (by omega), ?_, ⟨a, m, hc⟩, trivial⟩, hc⟩
  rw [cov_nil]; exact Finset.disjoint_empty_right _

def build (a m : ℕ) :
    Unit ⊕ (Σ m' : Fin m, Σ o : Fin (m - m' + 1), CC (a + o) m') → CC a m
  | Sum.inl _ => ⟨[Icc a (a+m)], single_ok a m⟩
  | Sum.inr ⟨m', o, w⟩ =>
    ⟨(Icc a (a+m) \ covered w.1) :: w.1, build_ok a m m' o m'.isLt o.isLt w.1 w.2⟩

theorem Icc_eq_aux {p q r s : ℕ} (h : Icc p (p+q) = Icc r (r+s)) : p = r ∧ q = s := by
  have h1 := (Finset.ext_iff.1 h p).1 (by simp)
  have h2 := (Finset.ext_iff.1 h r).2 (by simp)
  have h3 := (Finset.ext_iff.1 h (p+q)).1 (by simp)
  have h4 := (Finset.ext_iff.1 h (r+s)).2 (by simp)
  simp only [Finset.mem_Icc] at h1 h2 h3 h4
  omega

theorem Icc_ne_empty (a m : ℕ) : Icc a (a+m) ≠ ∅ :=
  (Finset.nonempty_Icc.2 (by omega)).ne_empty

theorem build_inj (a m : ℕ) : Function.Injective (build a m) := by
  rintro (⟨⟩ | ⟨m1, o1, w1, hw1⟩) (⟨⟩ | ⟨m2, o2, w2, hw2⟩) h
  · rfl
  · exfalso
    have h' := congrArg Subtype.val h
    simp only [build, List.cons.injEq] at h'
    obtain ⟨_, h''⟩ := h'
    subst h''
    have := hw2.2
    rw [cov_nil] at this
    exact Icc_ne_empty _ _ this.symm
  · exfalso
    have h' := congrArg Subtype.val h
    simp only [build, List.cons.injEq] at h'
    obtain ⟨_, h''⟩ := h'
    subst h''
    have := hw1.2
    rw [cov_nil] at this
    exact Icc_ne_empty _ _ this.symm
  · have h' := congrArg Subtype.val h
    simp only [build, List.cons.injEq] at h'
    obtain ⟨_, rfl⟩ := h'
    have := Icc_eq_aux (hw1.2.symm.trans hw2.2)
    have hm : m1 = m2 := Fin.ext this.2
    subst hm
    have ho : o1 = o2 := Fin.ext (by omega)
    subst ho
    rfl

theorem build_surj (a m : ℕ) : Function.Surjective (build a m) := by
  rintro ⟨w, hp, hc⟩
  cases w with
  | nil =>
    rw [cov_nil] at hc
    exact absurd hc.symm (Icc_ne_empty a m)
  | cons B w' =>
    obtain ⟨hne, hdisj, _, hpw'⟩ := (proper_cons _ _).1 hp
    cases w' with
    | nil =>
      refine ⟨Sum.inl (), ?_⟩
      apply Subtype.ext
      simp only [build]
      rw [cov_cons, cov_nil, Finset.union_empty] at hc
      rw [hc]
    | cons B' w'' =>
      obtain ⟨_, _, ⟨a', m', hcw⟩, _⟩ := (proper_cons _ _).1 hpw'
      rw [cov_cons] at hc
      have hsub : covered (B' :: w'') ⊆ Icc a (a+m) := by
        rw [← hc]; exact Finset.subset_union_right
      rw [hcw] at hsub
      have h1 := hsub (show a' ∈ Icc a' (a'+m') by simp)
      have h2 := hsub (show a'+m' ∈ Icc a' (a'+m') by simp)
      simp only [Finset.mem_Icc] at h1 h2
      have hlt : m' < m := by
        by_contra hge
        obtain ⟨x, hx⟩ := hne
        have hx1 : x ∈ Icc a (a+m) := by rw [← hc]; exact Finset.mem_union_left _ hx
        have hx2 : x ∈ covered (B' :: w'') := by
          rw [hcw]; simp only [Finset.mem_Icc] at hx1 ⊢; omega
        exact Finset.disjoint_left.1 hdisj hx hx2
      refine ⟨Sum.inr ⟨⟨m', hlt⟩, ⟨a' - a, by show a' - a < m - m' + 1; omega⟩, ⟨B' :: w'', hpw', ?_⟩⟩, ?_⟩
      · rw [hcw]
        have : a + (a' - a) = a' := by omega
        simp only [this]
      · apply Subtype.ext
        simp only [build]
        rw [← hc, Finset.union_sdiff_cancel_right hdisj]

theorem CC_card (m : ℕ) : ∀ a, Finite (CC a m) ∧ Nat.card (CC a m) = (uv m).1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a
  haveI hf : ∀ (m' : Fin m) (o : Fin (m - m' + 1)), Finite (CC (a + o) m') :=
    fun m' o => (ih m' m'.isLt (a + o)).1
  letI : ∀ (m' : Fin m) (o : Fin (m - m' + 1)), Fintype (CC (a + o) m') :=
    fun m' o => Fintype.ofFinite _
  have hb := build_surj a m
  have hi := build_inj a m
  refine ⟨Finite.of_surjective _ hb, ?_⟩
  rw [← Nat.card_eq_of_bijective _ ⟨hi, hb⟩, Nat.card_sum, Nat.card_unique, Nat.card_sigma]
  have key : ∀ m' : Fin m, Nat.card (Σ o : Fin (m - m' + 1), CC (a + o) m') =
      (m - m' + 1) * (uv m').1 := by
    intro m'
    rw [Nat.card_sigma,
      Finset.sum_const_nat (fun (o : Fin (m - m' + 1)) _ => (ih m' m'.isLt (a + o)).2),
      Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun m' _ => key m'),
    Fin.sum_univ_eq_sum_range (fun i => (m - i + 1) * (uv i).1) m]
  exact u_sum m

theorem cons_card (n : ℕ) : Nat.card (OMA.S_oeis_a007052.consecutive n) = (uv n).1 := by
  rw [← (CC_card n 0).2]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun w => by simp))

end A007052Sol

theorem OMA.solution : type_of% @OMA.S_oeis_a007052.main := by
  intro n
  refine ⟨?_, ?_⟩
  · rw [A007052Sol.restricted_eq, A007052Sol.cons_card]
  · rw [A007052Sol.restricted_eq, (A007052Sol.seq_eq n).1]
