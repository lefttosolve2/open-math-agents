import OMAReductions.R_mo_199797_R1
import Mathlib.Tactic

/-!
For the core automaton, both endpoints of an accepted path are useful and
all transitions have return paths. Write g for the original growth rate.
We compare the number of core words of length m to g raised to the power m.
-/

open OMA.S_mo_199797

private def Reach {α σ : Type} (M : NFA α σ) (p q : σ) : Prop :=
  ∃ w, Nonempty (M.Path p q w)

private theorem reflR {α σ : Type} (M : NFA α σ) (p : σ) : Reach M p p :=
  ⟨[], ⟨.nil _⟩⟩

private theorem consR {α σ : Type} {M : NFA α σ} {p q r : σ} {a}
    (h : q ∈ M.step p a) (h' : Reach M q r) : Reach M p r := by
  obtain ⟨w, ⟨path⟩⟩ := h'
  exact ⟨a :: w, ⟨.cons _ _ _ _ _ h path⟩⟩

private theorem path_transR {α σ : Type} {M : NFA α σ} {p q r : σ} {w}
    (h : M.Path p q w) (h' : Reach M q r) : Reach M p r := by
  induction h with
  | nil => exact h'
  | cons _ _ _ _ _ he _ ih => exact consR he (ih h')

private def Useful {α σ : Type} (M : NFA α σ) (p : σ) :=
  (∃ i ∈ M.start, Reach M i p) ∧ (∃ f ∈ M.accept, Reach M p f)

private noncomputable def coreNFA (A : InputNFA) : InputNFA := by
  classical
  exact { stateCount := A.stateCount
          alphabetSize := A.alphabetSize
          initial := fun p ↦ decide (Useful A.toNFA p)
          final := fun p ↦ decide (Useful A.toNFA p)
          transition := fun p a q ↦ decide (A.transition p a q = true ∧ Reach A.toNFA q p) }

private noncomputable def forward {α σ : Type} [Fintype σ] (M : NFA α σ) (p : σ) :
    Finset σ := by
  classical
  exact Finset.univ.filter (Reach M p)

private theorem rank_drop {α σ : Type} [Fintype σ] {M : NFA α σ} {p q : σ} {a}
    (he : q ∈ M.step p a) (hn : ¬Reach M q p) :
    (forward M q).card < (forward M p).card := by
  classical
  apply Finset.card_lt_card
  have hs : forward M q ⊆ forward M p := by
    intro r hr
    simp only [forward, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact consR he hr
  exact (Finset.ssubset_iff_of_subset hs).mpr ⟨p, by simpa [forward] using reflR M p, by simpa [forward] using hn⟩

private theorem core_letter (A : InputNFA) {p q : Fin A.stateCount} {a}
    (hp : Useful A.toNFA p) (hq : Useful A.toNFA q) (he : q ∈ A.toNFA.step p a)
    (hr : Reach A.toNFA q p) : 0 < wordCount (coreNFA A) 1 := by
  classical
  apply Fintype.card_pos_iff.mpr
  refine ⟨⟨fun _ ↦ a, NFA.accepts_iff_exists_path.mpr ⟨p, ?_, q, ?_, ?_⟩⟩⟩
  · exact decide_eq_true hp
  · exact decide_eq_true hq
  · have e' : q ∈ (coreNFA A).toNFA.step p a := by
      exact decide_eq_true (And.intro he hr)
    exact ⟨.cons _ _ _ _ _ e' (.nil _)⟩

/-- Without a core letter the forward set shrinks at every step along an accepting path. -/
private theorem acyclic_length (A : InputNFA) (hB : wordCount (coreNFA A) 1 = 0)
    {p f : Fin A.stateCount} {w} (P : A.toNFA.Path p f w) (hf : f ∈ A.toNFA.accept)
    (hi : ∃ i ∈ A.toNFA.start, Reach A.toNFA i p) :
    w.length < (forward A.toNFA p).card := by
  classical
  induction P with
  | nil t =>
    apply Finset.card_pos.mpr
    exact ⟨t, by simpa [forward] using reflR A.toNFA t⟩
  | cons q p f a w he tail ih =>
    have hq : ∃ i ∈ A.toNFA.start, Reach A.toNFA i q := by
      obtain ⟨i, hi, v, ⟨P⟩⟩ := hi
      exact ⟨i, hi, path_transR P (consR he (reflR _ _))⟩
    have ht : Reach A.toNFA q f := ⟨w, ⟨tail⟩⟩
    have hn : ¬Reach A.toNFA q p := by
      intro hr
      have h := core_letter A ⟨hi, f, hf, consR he ht⟩ ⟨hq, f, hf, ht⟩ he hr
      omega
    have hlt := rank_drop he hn
    have htail := ih hf hq
    simp only [List.length_cons]
    omega

private theorem zero_of_eventually_empty (A : InputNFA)
    (h : ∀ᶠ n in Filter.atTop, wordCount A (n+1) = 0) : growthRate A = 0 := by
  unfold growthRate
  have he : (fun n : ℕ ↦ Real.rpow (wordCount A (n+1) : ℝ) (1 / ((n:ℝ)+1)))
      =ᶠ[Filter.atTop] fun _ ↦ (0:ℝ) := by
    filter_upwards [h] with n hn
    rw [hn, Nat.cast_zero]
    exact Real.zero_rpow (by positivity)
  rw [Filter.limsup_congr he, Filter.limsup_const]

private theorem acyclic_rate (A : InputNFA) (hB : wordCount (coreNFA A) 1 = 0) :
    growthRate A = 0 := by
  classical
  apply zero_of_eventually_empty
  filter_upwards [Filter.eventually_ge_atTop A.stateCount] with n hn
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun ⟨w,hw⟩ ↦ ?_⟩
  obtain ⟨i, hi, f, hf, ⟨P⟩⟩ := NFA.accepts_iff_exists_path.mp hw
  have hl := acyclic_length A hB P hf ⟨i, hi, reflR _ _⟩
  have hc := Finset.card_le_univ (forward A.toNFA i)
  simp only [Fintype.card_fin, List.length_ofFn] at hc hl
  omega

private theorem suffix_of_supp {α σ : Type} [DecidableEq σ] {M : NFA α σ} {p q r} {w}
    (P : M.Path p q w) (hr : r ∈ P.supp) :
    ∃ v, v.length ≤ w.length ∧ Nonempty (M.Path r q v) := by
  induction P with
  | nil p => simp at hr; subst r; exact ⟨[], by simp, ⟨.nil _⟩⟩
  | cons t s u a x he tail ih =>
    simp only [NFA.Path.supp, Finset.mem_union, Finset.mem_singleton] at hr
    rcases hr with rfl | hr
    · exact ⟨_, le_rfl, ⟨.cons _ _ _ _ _ he tail⟩⟩
    · obtain ⟨v,hv,hw⟩ := ih hr
      exact ⟨v, by simp; omega, hw⟩

private theorem shortest_length {α σ : Type} [Fintype σ] [DecidableEq σ] {M : NFA α σ}
    {p q : σ} {w} (P : M.Path p q w)
    (h : ∀ v, Nonempty (M.Path p q v) → w.length ≤ v.length) :
    w.length + 1 ≤ P.supp.card := by
  induction P with
  | nil => simp
  | cons t s u a x he tail ih =>
    have hs : s ∉ tail.supp := by
      intro hs
      obtain ⟨v,hv,hpath⟩ := suffix_of_supp tail hs
      have := h v hpath
      simp at this
      omega
    have htail : x.length + 1 ≤ tail.supp.card := by
      apply ih
      rintro v ⟨V⟩
      simpa using h (a::v) ⟨.cons _ _ _ _ _ he V⟩
    simpa [hs] using Nat.succ_le_succ htail

private theorem short_return {α σ : Type} [Fintype σ] {M : NFA α σ} {p q}
    (h : Reach M p q) : ∃ w, w.length < Fintype.card σ ∧ Nonempty (M.Path p q w) := by
  classical
  have hex : ∃ n, ∃ w, w.length = n ∧ Nonempty (M.Path p q w) :=
    let ⟨w,hw⟩ := h; ⟨_,w,rfl,hw⟩
  obtain ⟨w, hw, ⟨P⟩⟩ := Nat.find_spec hex
  have hs := shortest_length P (fun v hv ↦ hw ▸ Nat.find_min' hex ⟨v,rfl,hv⟩)
  exact ⟨w, lt_of_lt_of_le (by omega : w.length < P.supp.card) (Finset.card_le_univ _), ⟨P⟩⟩

private noncomputable def rootCount (A : InputNFA) (n : ℕ) : ℝ :=
  (wordCount A (n+1) : ℝ) ^ (1 / ((n:ℝ)+1))

private theorem count_bound (A : InputNFA) (j : ℕ) : wordCount A j ≤ A.alphabetSize^j := by
  classical
  unfold wordCount
  simpa using Fintype.card_subtype_le (fun w : Fin j → Fin A.alphabetSize ↦
    List.ofFn w ∈ A.toNFA.accepts)

private theorem root_bound (A : InputNFA) (n : ℕ) : rootCount A n ≤ A.alphabetSize := by
  have h : (wordCount A (n+1):ℝ) ≤ (A.alphabetSize:ℝ)^(n+1) := by
    exact_mod_cast count_bound A (n+1)
  apply (Real.rpow_le_rpow (Nat.cast_nonneg _) h (by positivity : 0 ≤ 1 / ((n:ℝ)+1))).trans
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  push_cast
  rw [mul_one_div_cancel (by positivity), Real.rpow_one]

private theorem rate_bound (A : InputNFA) : growthRate A ≤ A.alphabetSize := by
  change Filter.limsup (rootCount A) _ ≤ _
  exact Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le Filter.atTop
    (x := (0:ℝ)) (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (Filter.Eventually.of_forall (root_bound A))

private theorem infinite_rate (A : InputNFA)
    (h : ∀ N, ∃ n ≥ N, 0 < wordCount A (n+1)) : 1 ≤ growthRate A := by
  change 1 ≤ Filter.limsup (rootCount A) _
  apply Filter.le_limsup_of_frequently_le _ (Filter.isBoundedUnder_of_eventually_le
    (Filter.Eventually.of_forall (root_bound A)))
  apply Filter.frequently_atTop.mpr
  intro N
  obtain ⟨n,hn,hc⟩ := h N
  exact ⟨n,hn, Real.one_le_rpow (by exact_mod_cast hc) (by positivity)⟩

private theorem root_pow (A : InputNFA) (n : ℕ) :
    rootCount A n ^ (n+1) = (wordCount A (n+1):ℝ) := by
  rw [rootCount, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  push_cast
  rw [one_div_mul_cancel (by positivity), Real.rpow_one]

private theorem block_rate (A : InputNFA) {W L a : ℕ} (hW : 0 < W) (hL : 0 < L)
    (h : ∀ j, W^j ≤ wordCount A (a+L*j)) :
    1 ≤ growthRate A ∧ (W:ℝ) ≤ growthRate A ^ L := by
  have hlen (j : ℕ) : j ≤ L*j := Nat.le_mul_of_pos_left j hL
  have hg : 1 ≤ growthRate A := by
    apply infinite_rate
    intro N
    have hlarge := hlen (N+1)
    refine ⟨a+L*(N+1)-1, by omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega)]
    exact (pow_pos hW _).trans_le (h _)
  refine ⟨hg, le_of_not_gt (fun hlt ↦ ?_)⟩
  let b := (W:ℝ)^(1/(L:ℝ))
  have hb0 : 0 < b := Real.rpow_pos_of_pos (by exact_mod_cast hW) _
  have hbp : b^L = W := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    rw [one_div_mul_cancel (by positivity), Real.rpow_one]
  have hgb : growthRate A < b := (pow_lt_pow_iff_left₀ (by linarith) hb0.le hL.ne').mp (hbp ▸ hlt)
  obtain ⟨c,hgc,hcb⟩ := exists_between hgb
  have hc : 0 < c := by linarith
  have hratio : 1 < (W:ℝ)/c^L := (one_lt_div (pow_pos hc _)).mpr
    ((pow_lt_pow_left₀ hcb hc.le hL.ne').trans_eq hbp)
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (c^a) hratio
  have he := Filter.eventually_lt_of_limsup_lt
    (show Filter.limsup (rootCount A) Filter.atTop < c from hgc)
    (Filter.isBoundedUnder_of_eventually_le (Filter.Eventually.of_forall (root_bound A)))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp he
  let j := N+J+1
  have hj : J ≤ j := by dsimp [j]; omega
  have hlen' : N+1 ≤ a+L*j := by have := hlen j; dsimp [j] at *; omega
  let n := a+L*j-1
  have hn : n+1 = a+L*j := Nat.sub_add_cancel (by omega)
  have hsmall := pow_le_pow_left₀ (show 0 ≤ rootCount A n from Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (hN n (by dsimp [n]; omega)).le (n+1)
  rw [root_pow, hn, pow_add, pow_mul] at hsmall
  have hcounts : (W:ℝ)^j ≤ wordCount A (a+L*j) := by exact_mod_cast h j
  have hlarge := hJ.trans_le (pow_le_pow_right₀ hratio.le hj)
  rw [div_pow, lt_div_iff₀ (by positivity)] at hlarge
  linarith

private noncomputable def wordsOf {α : Type} [Fintype α] (l : ℕ) (P : List α → Prop) :
    Finset (List α) := by
  classical
  exact (Finset.univ.filter (fun w : Fin l → α ↦ P (List.ofFn w))).map ⟨List.ofFn, List.ofFn_injective⟩

private theorem mem_wordsOf {α : Type} [Fintype α] {l : ℕ} {P : List α → Prop} {w : List α} :
    w ∈ wordsOf l P ↔ w.length = l ∧ P w := by
  classical
  constructor
  · rintro hw
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hw
    exact ⟨List.length_ofFn, (Finset.mem_filter.mp ha).2⟩
  · rintro ⟨rfl,h⟩
    apply Finset.mem_map.mpr
    exact ⟨w.get, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h⟩, List.ofFn_get w⟩

private theorem words_card (A : InputNFA) (n : ℕ) :
    (wordsOf n (· ∈ A.toNFA.accepts)).card = wordCount A n := by
  classical
  unfold wordsOf wordCount
  rw [Finset.card_map, Fintype.card_subtype]

private theorem append_path {α σ : Type} {M : NFA α σ} {p q r : σ} {x y : List α}
    (P : M.Path p q x) (Q : M.Path q r y) : Nonempty (M.Path p r (x++y)) := by
  induction P with
  | nil => exact ⟨Q⟩
  | cons t s u a w he _ ih =>
    obtain ⟨V⟩ := ih Q
    exact ⟨.cons _ _ _ _ _ he V⟩

private def sequenceWords {α γ : Type} (f : γ → List α) (j : ℕ) (v : Fin j → γ) :=
  (List.ofFn (fun i ↦ f (v i))).flatten

private theorem seq_succ {α γ : Type} (f : γ → List α) (j : ℕ) (v : Fin (j+1) → γ) :
    sequenceWords f (j+1) v = f (v 0) ++ sequenceWords f j (fun i ↦ v i.succ) := by
  simp [sequenceWords, List.ofFn_succ]

private theorem sequence_inj {α γ : Type} {f : γ → List α} (hf : Function.Injective f)
    {L : ℕ} (hL : ∀ x, (f x).length = L) (j : ℕ) :
    Function.Injective (sequenceWords f j) := by
  induction j with
  | zero => exact fun _ _ _ ↦ Subsingleton.elim _ _
  | succ j ih =>
    intro x y h
    simp only [sequenceWords, List.ofFn_succ, List.flatten_cons] at h
    obtain ⟨h0,hrest⟩ := List.append_inj h ((hL _).trans (hL _).symm)
    have hh := @ih (fun i ↦ x i.succ) (fun i ↦ y i.succ) hrest
    exact funext (Fin.cases (hf h0) (fun i ↦ congrFun hh i))

private theorem sequence_len {α γ : Type} {f : γ → List α}
    {L : ℕ} (hL : ∀ x, (f x).length = L) (j : ℕ) (v : Fin j → γ) :
    (sequenceWords f j v).length = L*j := by
  induction j with
  | zero => simp [sequenceWords]
  | succ j ih =>
    rw [seq_succ]
    simp [hL, ih, Nat.mul_succ, Nat.add_comm]

private theorem sequence_paths {α γ σ : Type} {M : NFA α σ} {p : σ} {f : γ → List α}
    (hf : ∀ x, Nonempty (M.Path p p (f x))) (j : ℕ) (v : Fin j → γ) :
    Nonempty (M.Path p p (sequenceWords f j v)) := by
  induction j with
  | zero => exact ⟨.nil _⟩
  | succ j ih =>
    obtain ⟨P⟩ := hf (v 0)
    obtain ⟨Q⟩ := ih (fun i ↦ v i.succ)
    rw [seq_succ]
    exact append_path P Q

private theorem lower_family (A : InputNFA) {γ : Type} [Fintype γ] {f : γ → List (Fin A.alphabetSize)}
    (hf : Function.Injective f) {L : ℕ} (hL : ∀ x, (f x).length = L) {p : Fin A.stateCount}
    (hp : Useful A.toNFA p) (hc : ∀ x, Nonempty (A.toNFA.Path p p (f x))) :
    ∃ a, ∀ j, Fintype.card γ ^ j ≤ wordCount A (a+L*j) := by
  classical
  obtain ⟨⟨i,hi,b,⟨P⟩⟩, t,ht,e,⟨Q⟩⟩ := hp
  refine ⟨b.length+e.length, fun j ↦ ?_⟩
  let W := wordsOf (b.length+e.length+L*j) (· ∈ A.toNFA.accepts)
  let pack (v : Fin j → γ) : W := ⟨b ++ sequenceWords f j v ++ e, by
    apply mem_wordsOf.mpr
    refine ⟨by simp [sequence_len hL, Nat.add_right_comm, Nat.add_assoc], NFA.accepts_iff_exists_path.mpr ?_⟩
    obtain ⟨T⟩ := sequence_paths hc j v
    obtain ⟨PQ⟩ := append_path P T
    exact ⟨i,hi,t,ht,append_path PQ Q⟩⟩
  have hinj : Function.Injective pack := by
    intro u v h
    exact sequence_inj hf hL j (List.append_cancel_left (List.append_cancel_right
      (congrArg Subtype.val h)))
  simpa [W, words_card] using Fintype.card_le_of_injective pack hinj

private theorem core_path (A : InputNFA) {p q : Fin A.stateCount} {w : List (Fin A.alphabetSize)}
    (P : (coreNFA A).toNFA.Path p q w) :
    Nonempty (A.toNFA.Path p q w) ∧ Reach A.toNFA q p := by
  classical
  induction P with
  | nil => exact ⟨⟨.nil _⟩, reflR _ _⟩
  | cons t s u a v he tail ih =>
    have he' : A.transition s a t = true ∧ Reach A.toNFA t s := of_decide_eq_true he
    obtain ⟨⟨T⟩, b, ⟨U⟩⟩ := ih
    exact ⟨⟨.cons _ _ _ _ _ he'.1 T⟩, path_transR U he'.2⟩

private noncomputable def bucket (A : InputNFA) (l : ℕ) (pair : Fin A.stateCount × Fin A.stateCount) :
    Finset (List (Fin A.alphabetSize)) :=
  wordsOf l (fun w ↦ Useful A.toNFA pair.1 ∧
    Nonempty ((coreNFA A).toNFA.Path pair.1 pair.2 w))

/-- Fix both endpoints and a shortest return word. Arbitrary sequences of words in this
bucket give distinct accepting words after inserting the returns and two fixed outer words. -/
private theorem bucket_growth (A : InputNFA) {p q : Fin A.stateCount} {l : ℕ} (hl : 0 < l)
    (hb : (bucket A l (p,q)).Nonempty) :
    1 ≤ growthRate A ∧ ((bucket A l (p,q)).card:ℝ) ≤ growthRate A ^ (l + (A.stateCount-1)) := by
  classical
  obtain ⟨w, hw⟩ := hb
  obtain ⟨_, hp, ⟨P⟩⟩ := mem_wordsOf.mp hw
  obtain ⟨ret, hret, ⟨R⟩⟩ := short_return (core_path A P).2
  let X := bucket A l (p,q)
  let f (u : X) := u.val ++ ret
  have hf : Function.Injective f := fun _ _ hh ↦ Subtype.ext (List.append_cancel_right hh)
  have hlen (u : X) : (f u).length = l + ret.length := by
    change (u.val ++ ret).length = _
    rw [List.length_append, (mem_wordsOf.mp u.property).1]
  have hloop (u : X) : Nonempty (A.toNFA.Path p p (f u)) := by
    obtain ⟨T⟩ := (mem_wordsOf.mp u.property).2.2
    obtain ⟨T'⟩ := (core_path A T).1
    exact append_path T' R
  obtain ⟨a,h⟩ := lower_family A hf hlen hp hloop
  have hX : 0 < Fintype.card X := by simpa [X] using Finset.card_pos.mpr (⟨w,hw⟩ : X.Nonempty)
  obtain ⟨hg,hW⟩ := block_rate A hX (by omega : 0 < l + ret.length) h
  refine ⟨hg, (by simpa [X] using hW : ((bucket A l (p,q)).card:ℝ) ≤ _).trans ?_⟩
  have hr : ret.length < A.stateCount := by simpa using hret
  exact pow_le_pow_right₀ hg (by omega)

private theorem covered (A : InputNFA) (l : ℕ) {w} (hw : w ∈ (coreNFA A).toNFA.accepts)
    (hl : w.length = l) :
    ∃ pq, w ∈ bucket A l pq := by
  classical
  obtain ⟨p,hp,q,_,P⟩ := NFA.accepts_iff_exists_path.mp hw
  exact ⟨(p,q), mem_wordsOf.mpr ⟨hl, of_decide_eq_true hp, P⟩⟩

private theorem core_rate_one (A : InputNFA) (hb : wordCount (coreNFA A) 1 ≠ 0) :
    1 ≤ growthRate A := by
  classical
  rw [← words_card] at hb
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hb)
  obtain ⟨hl,hw⟩ := mem_wordsOf.mp hw
  obtain ⟨⟨p,q⟩, h⟩ := covered A 1 hw hl
  exact (bucket_growth A (by decide : 0 < 1) ⟨w,h⟩).1

private theorem core_upper (A : InputNFA) (l : ℕ) (hl : 0 < l) (hg : 1 ≤ growthRate A) :
    (wordCount (coreNFA A) l : ℝ) ≤ (A.stateCount:ℝ)^2 * growthRate A^(A.stateCount-1) *
      growthRate A^l := by
  classical
  let E := (Finset.univ : Finset (Fin A.stateCount × Fin A.stateCount))
  have hsub : wordsOf l (· ∈ (coreNFA A).toNFA.accepts) ⊆ E.biUnion (bucket A l) := by
    intro w hw
    obtain ⟨hl,ha⟩ := mem_wordsOf.mp hw
    obtain ⟨pq,h⟩ := covered A l ha hl
    exact Finset.mem_biUnion.mpr ⟨pq, Finset.mem_univ _,h⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [words_card] at hcard
  calc
    _ ≤ ∑ pq ∈ E, ((bucket A l pq).card:ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _pq ∈ E, growthRate A ^ (l + (A.stateCount-1)) := by
      apply Finset.sum_le_sum
      rintro ⟨p,q⟩ _
      by_cases h : (bucket A l (p,q)).Nonempty
      · exact (bucket_growth A hl h).2
      · simp [Finset.not_nonempty_iff_eq_empty.mp h, pow_nonneg (by linarith : 0 ≤ growthRate A)]
    _ = _ := by simp [E, pow_add, pow_two]; ring

/-- The cover allows up to b arbitrary blocks among j blocks. Every other block belongs
to the core language. An unrestricted short suffix comes from R. -/
private noncomputable def blockCover {α : Type} [DecidableEq α]
    (G D R : Finset (List α)) : ℕ → ℕ → Finset (List α)
  | 0, _ => R
  | j+1, 0 => Finset.image₂ (· ++ ·) G (blockCover G D R j 0)
  | j+1, b+1 => Finset.image₂ (· ++ ·) G (blockCover G D R j (b+1)) ∪
      Finset.image₂ (· ++ ·) D (blockCover G D R j b)

private theorem cover_good {α : Type} [DecidableEq α] {G D R : Finset (List α)}
    {b j : ℕ} {x y} (hx : x ∈ G) (hy : y ∈ blockCover G D R j b) :
    x++y ∈ blockCover G D R (j+1) b := by
  cases b with
  | zero => exact Finset.mem_image₂_of_mem hx hy
  | succ b => exact Finset.mem_union_left _ (Finset.mem_image₂_of_mem hx hy)

private theorem path_split {α σ : Type} {M : NFA α σ} {p f} {x y : List α}
    (P : Nonempty (M.Path p f (x++y))) : ∃ q, Nonempty (M.Path p q x) ∧ Nonempty (M.Path q f y) := by
  have hh := NFA.mem_evalFrom_iff_nonempty_path.mpr P
  rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists] at hh
  obtain ⟨q,h1,h2⟩ := hh
  exact ⟨q,NFA.mem_evalFrom_iff_nonempty_path.mp h1, NFA.mem_evalFrom_iff_nonempty_path.mp h2⟩

private theorem lift_core (A : InputNFA) {p q : Fin A.stateCount} {w : List (Fin A.alphabetSize)}
    (P : A.toNFA.Path p q w) (hr : Reach A.toNFA q p) :
    Nonempty ((coreNFA A).toNFA.Path p q w) := by
  classical
  induction P with
  | nil => exact ⟨.nil _⟩
  | cons t s u a v he T ih =>
    have h' : Reach A.toNFA t s := path_transR T hr
    obtain ⟨_,⟨U⟩⟩ := hr
    obtain ⟨V⟩ := ih (path_transR U (consR he (reflR _ _)))
    exact ⟨.cons _ _ _ _ _ (decide_eq_true (And.intro he h')) V⟩

private theorem accepted_cover (A : InputNFA) (m r j : ℕ) {w : List (Fin A.alphabetSize)}
    (hlen : w.length = m*j+r) {p f : Fin A.stateCount} (P : A.toNFA.Path p f w)
    (hi : ∃ i ∈ A.toNFA.start, Reach A.toNFA i p) (hf : f ∈ A.toNFA.accept) (b : ℕ)
    (hb : (forward A.toNFA p).card ≤ b) :
    w ∈ blockCover (wordsOf (α := Fin A.alphabetSize) m (· ∈ (coreNFA A).toNFA.accepts))
      (wordsOf m (fun _ : List (Fin A.alphabetSize) ↦ True)) (wordsOf r (fun _ ↦ True)) j b := by
  classical
  induction j generalizing w p b with
  | zero => exact mem_wordsOf.mpr ⟨by simpa using hlen, trivial⟩
  | succ j ih =>
    let x := w.take m
    let y := w.drop m
    have hw : x ++ y = w := List.take_append_drop _ _
    have hlen' : w.length = m*j+m+r := by simpa [Nat.mul_succ] using hlen
    have hx : x.length = m := by simp [x, Nat.min_eq_left (by omega : m ≤ w.length)]
    have hy : y.length = m*j+r := by simp [y]; omega
    have hp' : Nonempty (A.toNFA.Path p f (x++y)) := hw ▸ ⟨P⟩
    obtain ⟨q,⟨Q⟩,⟨T⟩⟩ := path_split hp'
    have hsub : forward A.toNFA q ⊆ forward A.toNFA p := by
      intro t h
      simp only [forward, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      exact path_transR Q h
    have hi' : ∃ i ∈ A.toNFA.start, Reach A.toNFA i q := by
      obtain ⟨i,h,v,⟨I⟩⟩ := hi
      exact ⟨i,h,path_transR I ⟨x,⟨Q⟩⟩⟩
    rw [← hw]
    by_cases hr : Reach A.toNFA q p
    · apply cover_good _ (ih hy T hi' b ((Finset.card_le_card hsub).trans hb))
      apply mem_wordsOf.mpr
      refine ⟨hx, NFA.accepts_iff_exists_path.mpr ⟨p, ?_, q, ?_, lift_core A Q hr⟩⟩
      · exact decide_eq_true (show Useful A.toNFA p from ⟨hi, f,hf,w,⟨P⟩⟩)
      · exact decide_eq_true (show Useful A.toNFA q from ⟨hi',f,hf,y,⟨T⟩⟩)
    · have hd := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
        ⟨p, by simpa [forward] using reflR A.toNFA p, by simpa [forward] using hr⟩)
      cases b with
      | zero => omega
      | succ b =>
        exact Finset.mem_union_right _ (Finset.mem_image₂_of_mem (mem_wordsOf.mpr ⟨hx,trivial⟩)
          (ih hy T hi' b (by omega)))

/-- Giving weight t to each unit of the exceptional-block budget bounds the recurrence
by an exponential in j with base v arbitrarily close to the number of core blocks. -/
private theorem cover_card {α : Type} [DecidableEq α] (G D R : Finset (List α))
    {t v : ℝ} (ht : 1 ≤ t) (hv : 0 ≤ v) (hs : (G.card:ℝ)*t + D.card ≤ v*t)
    (j b : ℕ) : ((blockCover G D R j b).card:ℝ) ≤ R.card * v^j * t^b := by
  classical
  have ht' : 0 < t := by linarith
  have hG : (G.card:ℝ) ≤ v := by nlinarith [Nat.cast_nonneg (α := ℝ) D.card]
  induction j generalizing b with
  | zero =>
    simpa [blockCover] using
      (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) R.card) (one_le_pow₀ ht (n := b)))
  | succ j ih =>
    cases b with
    | zero =>
      have h := Finset.card_image₂_le (fun (x y : List α) ↦ x++y) G (blockCover G D R j 0)
      calc
        ((blockCover G D R (j+1) 0).card : ℝ) ≤ G.card * ((blockCover G D R j 0).card:ℝ) := by
          exact_mod_cast h
        _ ≤ v * (R.card * v^j * t^0) := by gcongr; exact ih 0
        _ = _ := by ring
    | succ b =>
      have h := (Finset.card_union_le
        (Finset.image₂ (fun (x y : List α) ↦ x++y) G (blockCover G D R j (b+1)))
        (Finset.image₂ (fun (x y : List α) ↦ x++y) D (blockCover G D R j b))).trans
        (Nat.add_le_add (Finset.card_image₂_le ..) (Finset.card_image₂_le ..))
      calc
        ((blockCover G D R (j+1) (b+1)).card:ℝ) ≤
            G.card * ((blockCover G D R j (b+1)).card:ℝ) +
            D.card * ((blockCover G D R j b).card:ℝ) := by exact_mod_cast h
        _ ≤ G.card * (R.card * v^j * t^(b+1)) + D.card * (R.card * v^j * t^b) := by
          gcongr <;> apply ih
        _ = (G.card*t + D.card)*(R.card * v^j * t^b) := by ring
        _ ≤ (v*t)*(R.card * v^j * t^b) := by gcongr
        _ = _ := by ring

private theorem all_words_card (d l : ℕ) :
    (wordsOf l (fun _ : List (Fin d) ↦ True)).card = d^l := by
  classical
  simp [wordsOf]

private theorem count_upper (A : InputNFA) (m : ℕ) (hm : 0 < m) {c : ℝ}
    (hc : 0 < c) (hx : (wordCount (coreNFA A) m:ℝ) < c^m) :
    ∃ K : ℝ, ∀ n, (wordCount A n:ℝ) ≤ K * c^n := by
  classical
  let G := wordsOf (α := Fin A.alphabetSize) m (· ∈ (coreNFA A).toNFA.accepts)
  let D := wordsOf m (fun _ : List (Fin A.alphabetSize) ↦ True)
  have hgc : G.card = wordCount (coreNFA A) m := words_card (coreNFA A) m
  have hpos : 0 < c^m - (G.card:ℝ) := by rw [hgc]; linarith
  let t := 1 + (D.card:ℝ)/(c^m - (G.card:ℝ))
  have ht : 1 ≤ t := by dsimp [t]; linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) D.card) hpos.le]
  have hs : (G.card:ℝ)*t + D.card ≤ c^m*t := by
    have he := div_mul_cancel₀ (D.card:ℝ) hpos.ne'
    dsimp [t]
    nlinarith
  refine ⟨((A.alphabetSize:ℝ)+1)^m * t^A.stateCount * (max 1 (1/c))^m, fun n ↦ ?_⟩
  let r := n % m
  let j := n / m
  let R := wordsOf r (fun _ : List (Fin A.alphabetSize) ↦ True)
  have hsplit : m*j+r = n := Nat.div_add_mod n m
  have hsub : wordsOf n (· ∈ A.toNFA.accepts) ⊆ blockCover G D R j A.stateCount := by
    intro w hw
    obtain ⟨hw,ha⟩ := mem_wordsOf.mp hw
    obtain ⟨p,hp,f,hf,⟨P⟩⟩ := NFA.accepts_iff_exists_path.mp ha
    apply accepted_cover A m r j (hw.trans hsplit.symm) P ⟨p,hp,reflR _ _⟩ hf
    simpa using Finset.card_le_univ (forward A.toNFA p)
  have hcount := Finset.card_le_card hsub
  rw [words_card] at hcount
  have hr : r ≤ m := (Nat.mod_lt _ hm).le
  have hR : (R.card:ℝ) ≤ ((A.alphabetSize:ℝ)+1)^m := by
    rw [show R.card = A.alphabetSize^r from all_words_card _ _]
    push_cast
    calc
      _ ≤ ((A.alphabetSize:ℝ)+1)^r := by gcongr; linarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) A.alphabetSize]) hr
  have haux : (1/c)^r ≤ (max 1 (1/c))^m :=
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hr)
  have hc' : c^(m*j) ≤ (max 1 (1/c))^m * c^n := by
    rw [← hsplit, pow_add]
    have hscale := mul_le_mul_of_nonneg_right haux (pow_pos hc r).le
    rw [div_pow, one_pow, div_mul_cancel₀ _ (pow_pos hc _).ne'] at hscale
    nlinarith [mul_le_mul_of_nonneg_left hscale (pow_pos hc (m*j)).le]
  calc
    (wordCount A n:ℝ) ≤ (blockCover G D R j A.stateCount).card := by exact_mod_cast hcount
    _ ≤ (R.card:ℝ) * (c^m)^j * t^A.stateCount :=
      cover_card G D R ht (pow_nonneg (by linarith) _) hs j A.stateCount
    _ = (R.card:ℝ) * t^A.stateCount * c^(m*j) := by rw [pow_mul]; ring
    _ ≤ (((A.alphabetSize:ℝ)+1)^m * t^A.stateCount) * ((max 1 (1/c))^m * c^n) := by gcongr
    _ = _ := by ring

private theorem rate_of_majorant (A : InputNFA) {K c : ℝ} (hc : 0 < c)
    (h : ∀ n, (wordCount A n:ℝ) ≤ K*c^n) : growthRate A ≤ c := by
  by_contra! hh
  obtain ⟨d,hcd,hdg⟩ := exists_between hh
  have hratio : 1 < d/c := (one_lt_div hc).mpr hcd
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt K hratio
  have he : ∀ᶠ n in Filter.atTop, rootCount A n ≤ d := by
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hr := hN.le.trans (pow_le_pow_right₀ hratio.le (by omega : N ≤ n+1))
    rw [div_pow, le_div_iff₀ (pow_pos hc _)] at hr
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hc.le.trans hcd.le)
      (Nat.succ_ne_zero n)).mp
    change rootCount A n ^ (n+1) ≤ d^(n+1)
    rw [root_pow]
    exact (h _).trans hr
  have hle : growthRate A ≤ d := Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le Filter.atTop (x := (0:ℝ))
      (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)) he
  linarith

private theorem core_lower (A : InputNFA) (m : ℕ) (hm : 0 < m) (hg : 1 ≤ growthRate A) :
    growthRate A ^ m ≤ (wordCount (coreNFA A) m:ℝ) := by
  by_contra! hh
  let C := wordCount (coreNFA A) m
  let b := (C:ℝ)^(1/(m:ℝ))
  have hb : 0 ≤ b := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hbp : b^m = (C:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    rw [one_div_mul_cancel (by positivity), Real.rpow_one]
  have hb' : b < growthRate A := (pow_lt_pow_iff_left₀ hb (by linarith) hm.ne').mp
    (hbp.trans_lt hh)
  obtain ⟨c,hbc,hcg⟩ := exists_between hb'
  have hx := pow_lt_pow_left₀ hbc hb hm.ne'
  rw [hbp] at hx
  obtain ⟨K,hK⟩ := count_upper A m hm (hb.trans_lt hbc) hx
  exact hcg.not_ge (rate_of_majorant A (hb.trans_lt hbc) hK)

private theorem bern_scale {k : ℕ} (hk : 2 ≤ k) :
    2 ≤ (1 + 1 / (2*(k:ℝ)))^(2*k) := by
  have hx : 0 < (2:ℝ)*k := by positivity
  have hh := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(2*(k:ℝ)) by linarith [one_div_pos.mpr hx]) (2*k)
  push_cast at hh
  rw [show 2*(k:ℝ)*(1/(2*(k:ℝ))) = 1 by field_simp] at hh
  linarith

private theorem transfer {n d k m c : ℕ} {g e z : ℝ} (hk : 2 ≤ k)
    (hm : m = 2*k*(1+2*n+d*(n-1))) (hg : 1 ≤ g) (hd : g ≤ d)
    (hL : g^m ≤ (c:ℝ)) (hU : (c:ℝ) ≤ (n:ℝ)^2 * g^(n-1) * g^m)
    (heL : (3/4:ℝ)*c ≤ e) (heU : e ≤ (5/4:ℝ)*c)
    (hz : |z-e^(1/(m:ℝ))| ≤ 1/(2*(k:ℝ))) : |z-g| ≤ g/(k:ℝ) := by
  let t := 1 + 1/(2*(k:ℝ))
  have ht : 0 < t := by dsimp [t]; positivity
  have hM : 0 < m := by rw [hm]; positivity
  have hbase : (2:ℝ)^(1+2*n+d*(n-1)) ≤ t^m := by
    rw [hm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (bern_scale hk) _
  have hn : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n := n)))
  have hD : g ≤ (2:ℝ)^d := hd.trans (by exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n := d))))
  have hn2 : (n:ℝ)^2 ≤ 2^(2*n) := by
    rw [Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hn _
  have hd' : g^(n-1) ≤ (2:ℝ)^(d*(n-1)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) hD _
  have hmul : (5/4:ℝ)*n^2*g^(n-1) ≤ t^m := by
    apply le_trans _ hbase
    rw [pow_add, pow_add, pow_one]
    gcongr
    norm_num
  have htm : 2 ≤ t^m := by
    apply le_trans _ hbase
    calc
      (2:ℝ) = 2^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have he0 : 0 ≤ e := by linarith [Nat.cast_nonneg (α := ℝ) c]
  have hroot : (e^(1/(m:ℝ)))^m = e := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul he0]
    have hm' : (m:ℝ) ≠ 0 := by positivity
    simp [hm']
  have eup : e ≤ (g*t)^m := by
    rw [mul_pow]
    have hh := mul_le_mul_of_nonneg_right hmul (show 0 ≤ g^m by positivity)
    linarith [mul_le_mul_of_nonneg_left hU (by norm_num : (0:ℝ) ≤ 5/4)]
  have elo : (g/t)^m ≤ e := by
    rw [div_pow, div_le_iff₀ (pow_pos ht _)]
    nlinarith [mul_le_mul_of_nonneg_left htm he0]
  have hup : e^(1/(m:ℝ)) ≤ g*t := by
    apply le_of_not_gt
    intro h
    have := pow_lt_pow_left₀ h (by positivity) hM.ne'
    linarith
  have hlo : g/t ≤ e^(1/(m:ℝ)) := by
    apply le_of_not_gt
    intro h
    have := pow_lt_pow_left₀ h (Real.rpow_nonneg he0 _) hM.ne'
    linarith
  have hlow : g*(1-1/(2*(k:ℝ))) ≤ g/t := by
    apply (le_div_iff₀ ht).mpr
    dsimp [t]
    nlinarith [mul_nonneg (show 0 ≤ g by linarith) (sq_nonneg (1/(2*(k:ℝ))))]
  have hk' : 0 < (k:ℝ) := by positivity
  have hδ : 0 ≤ 1/(2*(k:ℝ)) := by positivity
  have hgd := mul_le_mul_of_nonneg_right hg hδ
  rcases abs_le.mp hz with ⟨hz1,hz2⟩
  dsimp [t] at hup
  have hv : g/(k:ℝ) = 2*(g*(1/(2*(k:ℝ)))) := by field_simp
  rw [hv, abs_le]
  constructor <;> nlinarith

theorem OMA.solution : OMA.R_mo_199797_R1.H2 := by
  classical
  intro A k hk u B m e z h
  have hB : B = coreNFA A := by
    dsimp only [B,u,coreNFA,Useful,Reach]
    congr! <;> exact decide_eq_decide.mpr Iff.rfl
  rw [hB] at h
  split at h
  · rename_i hz
    simp [h, acyclic_rate A hz]
  · rename_i hn
    have hg := core_rate_one A hn
    apply transfer hk (show m = 2*k*(1+2*A.stateCount+A.alphabetSize*(A.stateCount-1)) from rfl)
      hg (rate_bound A) _ (core_upper A m (by dsimp [m]; positivity) hg) h.1 h.2.1 h.2.2
    exact core_lower A m (by dsimp [m]; positivity) hg
