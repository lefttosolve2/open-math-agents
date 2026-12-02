import OMAStatements.S_oeis_a187384

namespace OMA.S_oeis_a187384

open Finset




instance (n k : ℕ) : DecidablePred (IsTour n k) := fun p => by unfold IsTour; infer_instance


/-! ## Tours as a starting square and a displacement sequence -/

/-- Prefix sums of a displacement sequence. -/
def ch {m : ℕ} (D : Fin m → ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => 0
  | i + 1 => ch D i + (if h : i < m then D ⟨i, h⟩ else 0)

def pre {m : ℕ} (D : Fin m → ℤ × ℤ) (i : Fin (m + 1)) : ℤ × ℤ := ch D i.val

/-- The displacements of a walk. -/
def ci {n m : ℕ} (p : Fin (m + 1) → Fin n × Fin n) (j : Fin m) : ℤ × ℤ :=
  toZ (p j.succ) - toZ (p j.castSucc)

lemma ay {n : ℕ} {q q' : Fin n × Fin n} (h : toZ q = toZ q') : q = q' := by
  unfold toZ at h
  simp only [Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

lemma bk {n m : ℕ} (p : Fin (m + 1) → Fin n × Fin n) :
    ∀ i : Fin (m + 1), toZ (p i) = toZ (p 0) + pre (ci p) i := by
  intro i
  induction i using Fin.induction with
  | zero => simp [pre, ch]
  | succ j ih =>
    have e : pre (ci p) j.succ = pre (ci p) j.castSucc + ci p j := by
      simp only [pre, Fin.val_succ, Fin.coe_castSucc, ch, dif_pos j.isLt]
    rw [e, ← add_assoc, ← ih]
    simp only [ci]
    abel

/-- `z` lies on the n X n board. -/
def InB (n : ℕ) (z : ℤ × ℤ) : Prop := 0 ≤ z.1 ∧ z.1 < n ∧ 0 ≤ z.2 ∧ z.2 < n

instance (n : ℕ) (z : ℤ × ℤ) : Decidable (InB n z) := by unfold InB; infer_instance

lemma az {n : ℕ} (q : Fin n × Fin n) : InB n (toZ q) := by
  unfold InB toZ
  dsimp only
  exact ⟨by positivity, by exact_mod_cast q.1.isLt, by positivity, by exact_mod_cast q.2.isLt⟩

/-- The square with integer coordinates `z`, when `z` is on the board. -/
def cj {n : ℕ} (z : ℤ × ℤ) (h : InB n z) : Fin n × Fin n :=
  (⟨z.1.toNat, by have := h.2.1; have := h.1; omega⟩, ⟨z.2.toNat, by have := h.2.2.2; have := h.2.2.1; omega⟩)

lemma am {n : ℕ} (z : ℤ × ℤ) (h : InB n z) : toZ (cj z h) = z := by
  unfold toZ cj
  ext
  · simp only; exact Int.toNat_of_nonneg h.1
  · simp only; exact Int.toNat_of_nonneg h.2.2.1

lemma Y {n m : ℕ} (p : Fin (m + 1) → Fin n × Fin n) :
    IsTour n (m + 1) p ↔ Function.Injective p ∧ ∀ j : Fin m, ci p j ∈ moves := by
  unfold IsTour ci
  constructor
  · rintro ⟨hi, hs⟩
    exact ⟨hi, fun j => hs j.castSucc j.succ (by simp)⟩
  · rintro ⟨hi, hs⟩
    refine ⟨hi, fun i j hij => ?_⟩
    have hi' : i.val < m := by have := j.isLt; omega
    have e1 : i = (⟨i.val, hi'⟩ : Fin m).castSucc := Fin.ext rfl
    have e2 : j = (⟨i.val, hi'⟩ : Fin m).succ := Fin.ext (by simp [hij])
    rw [e1, e2]
    exact hs ⟨i.val, hi'⟩

/-- The starting squares of a walk with displacements `D` that stay on the board. -/
def bl (n : ℕ) {m : ℕ} (D : Fin m → ℤ × ℤ) : Finset (Fin n × Fin n) :=
  univ.filter (fun s => ∀ i : Fin (m + 1), InB n (toZ s + pre D i))

theorem an (n m : ℕ) :
    ((univ : Finset (Fin (m + 1) → Fin n × Fin n)).filter (IsTour n (m + 1))).card =
      ∑ D ∈ Fintype.piFinset (fun _ : Fin m => moves.toFinset),
        if Function.Injective (pre D) then (bl n D).card else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := ci) (t := Fintype.piFinset
    (fun _ : Fin m => moves.toFinset))]
  · refine Finset.sum_congr rfl (fun D hD => ?_)
    rw [Fintype.mem_piFinset] at hD
    split_ifs with hSA
    · refine Finset.card_bij' (fun p _ => p 0)
        (fun s hs => fun i => cj (toZ s + pre D i) ((Finset.mem_filter.1 hs).2 i)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [bl, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i => ?_⟩
        rw [← hp.2, ← bk]
        exact az _
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨(Y _).2 ⟨?_, ?_⟩, ?_⟩
        · intro i i' h
          have h' := congrArg toZ h
          rw [am, am] at h'
          exact hSA (add_left_cancel h')
        · intro j
          simp only [ci, am]
          have e : pre D j.succ = pre D j.castSucc + D j := by
            simp only [pre, Fin.val_succ, Fin.val_castSucc, ch, dif_pos j.isLt]
          rw [e]
          simpa [List.mem_toFinset] using hD j
        · funext j
          simp only [ci, am]
          have e : pre D j.succ = pre D j.castSucc + D j := by
            simp only [pre, Fin.val_succ, Fin.val_castSucc, ch, dif_pos j.isLt]
          rw [e]
          abel
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        funext i
        apply ay
        rw [am, ← hp.2, ← bk]
      · intro s hs
        apply ay
        rw [am]
        have e : pre D 0 = 0 := rfl
        rw [e, add_zero]
    · rw [Finset.card_eq_zero]
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hp, hd⟩
      apply hSA
      intro i i' h
      have hi := ((Y p).1 hp).1
      apply hi
      apply ay
      rw [bk p i, bk p i', hd, h]
  · intro p hp
    have hp' : IsTour n (m + 1) p := (Finset.mem_filter.1 hp).2
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    simpa [List.mem_toFinset] using ((Y p).1 hp').2 j

/-! ## Counting the starting squares -/

/-- The squares `x` of a ck of length n with `0 ≤ x + c i < n` for every `i`. -/
def ck (n : ℕ) {m : ℕ} (c : Fin (m + 1) → ℤ) : Finset (Fin n) :=
  univ.filter (fun x => ∀ i, 0 ≤ (x : ℤ) + c i ∧ (x : ℤ) + c i < n)

lemma af (n : ℕ) {m : ℕ} (D : Fin m → ℤ × ℤ) :
    (bl n D).card = (ck n (fun i => (pre D i).1)).card * (ck n (fun i => (pre D i).2)).card := by
  have e : bl n D = ck n (fun i => (pre D i).1) ×ˢ ck n (fun i => (pre D i).2) := by
    ext s
    simp only [bl, ck, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · intro h
      exact ⟨fun i => ⟨(h i).1, (h i).2.1⟩, fun i => ⟨(h i).2.2.1, (h i).2.2.2⟩⟩
    · rintro ⟨h1, h2⟩ i
      exact ⟨(h1 i).1, (h1 i).2, (h2 i).1, (h2 i).2⟩
  rw [e, Finset.card_product]

/-- The cb of the offsets `c`: largest minus smallest. -/
def cb {m : ℕ} (c : Fin (m + 1) → ℤ) : ℕ :=
  ((univ.sup' univ_nonempty c) - (univ.inf' univ_nonempty c)).toNat

lemma ag (n : ℕ) {m : ℕ} (c : Fin (m + 1) → ℤ) (h0 : c 0 = 0) :
    (ck n c).card = n - cb c := by
  set S := univ.sup' univ_nonempty c with hS
  set I := univ.inf' univ_nonempty c with hI
  have hle : ∀ i, c i ≤ S := fun i => Finset.le_sup' c (Finset.mem_univ i)
  have hge : ∀ i, I ≤ c i := fun i => Finset.inf'_le c (Finset.mem_univ i)
  obtain ⟨iS, -, hiS⟩ := Finset.exists_mem_eq_sup' univ_nonempty c
  obtain ⟨iI, -, hiI⟩ := Finset.exists_mem_eq_inf' univ_nonempty c
  have hS0 : 0 ≤ S := h0 ▸ hle 0
  have hI0 : I ≤ 0 := h0 ▸ hge 0
  have e : ck n c = (univ : Finset (Fin n)).filter
      (fun x => (-I).toNat ≤ x.val ∧ x.val + S.toNat < n) := by
    ext x
    simp only [ck, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have h1 := (h iI).1
      have h2 := (h iS).2
      rw [← hiI] at h1
      rw [← hiS] at h2
      constructor <;> omega
    · rintro ⟨h1, h2⟩ i
      have := hle i
      have := hge i
      constructor <;> omega
  rw [e]
  have e2 : ((univ : Finset (Fin n)).filter
      (fun x => (-I).toNat ≤ x.val ∧ x.val + S.toNat < n)).map Fin.valEmbedding =
      Finset.Ico (-I).toNat (n - S.toNat) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    constructor
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      constructor <;> omega
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, by omega⟩, ⟨h1, by simp; omega⟩, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, e2, Nat.card_Ico]
  unfold cb
  rw [← hS, ← hI]
  omega

/-- The cb and height of the walk with displacements `D`. -/
def wX {m : ℕ} (D : Fin m → ℤ × ℤ) : ℕ := cb (fun i => (pre D i).1)
def wY {m : ℕ} (D : Fin m → ℤ × ℤ) : ℕ := cb (fun i => (pre D i).2)

theorem ah (n : ℕ) : a n = ∑ D ∈ Fintype.piFinset (fun _ : Fin 9 => moves.toFinset),
    if Function.Injective (pre D) then (n - wX D) * (n - wY D) else 0 := by
  unfold a
  rw [an n 9]
  refine Finset.sum_congr rfl (fun D _ => ?_)
  split_ifs
  · rw [af, ag _ _ (by simp [pre, ch]), ag _ _ (by simp [pre, ch])]
    rfl
  · rfl

/-! ## The entry's formulas -/

/-- The self-avoiding displacement sequences. -/
def SA : Finset (Fin 9 → ℤ × ℤ) :=
  (Fintype.piFinset (fun _ : Fin 9 => moves.toFinset)).filter (fun D => Function.Injective (pre D))

theorem Z (n : ℕ) : a n = ∑ D ∈ SA, (n - wX D) * (n - wY D) := by
  rw [ah, SA, Finset.sum_filter]

/-- A sum over the displacement sequences, one move at a time (so the kernel enumerates the
sequences as nested sums over the moves). -/
lemma T {β : Type*} [AddCommMonoid β] {m : ℕ} (S : Finset (ℤ × ℤ))
    (F : (Fin (m + 1) → ℤ × ℤ) → β) :
    ∑ D ∈ Fintype.piFinset (fun _ : Fin (m + 1) => S), F D =
      ∑ v ∈ S, ∑ D ∈ Fintype.piFinset (fun _ : Fin m => S), F (Fin.cons v D) := by
  rw [← Finset.sum_product' (f := fun v D => F (Fin.cons v D))]
  refine Finset.sum_bij' (fun D _ => (D 0, Fin.tail D)) (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro D hD
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hD ⊢
    exact ⟨hD 0, fun i => hD i.succ⟩
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro i
    exact Fin.cases (by simpa using hp.1) (fun j => by simpa using hp.2 j) i
  · intro D _
    simp
  · intro p _
    simp
  · intro D _
    simp

lemma U {β : Type*} [AddCommMonoid β] (S : Finset (ℤ × ℤ)) (F : (Fin 0 → ℤ × ℤ) → β) :
    ∑ D ∈ Fintype.piFinset (fun _ : Fin 0 => S), F D = F Fin.elim0 := by
  have e : Fintype.piFinset (fun _ : Fin 0 => S) = {Fin.elim0} := by
    ext D
    simp only [Fintype.mem_piFinset, Finset.mem_singleton]
    constructor
    · intro _; funext i; exact i.elim0
    · intro _ i; exact i.elim0
  rw [e, Finset.sum_singleton]

/-! ## Enumerating the move sequences as lists (cheap for the kernel) -/

/-- The squares visited from `p` along the moves `L`. -/
def ao (p : ℤ × ℤ) : List (ℤ × ℤ) → List (ℤ × ℤ)
  | [] => [p]
  | v :: L => p :: ao (p + v) L

/-- Width of a list of integers together with 0: largest minus smallest. -/
def lw (l : List ℤ) : ℕ := (l.foldr max 0 - l.foldr min 0).toNat

/-- All lists of `m` moves. -/
def cl : ℕ → List (List (ℤ × ℤ))
  | 0 => [[]]
  | m + 1 => moves.flatMap (fun v => (cl m).map (v :: ·))

/-- The summand of a statistic `φ (w, h)` for the move list `L` (0 unless self-avoiding). -/
def cm {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (L : List (ℤ × ℤ)) : M :=
  if (ao 0 L).Nodup then
    φ (lw ((ao 0 L).map Prod.fst)) (lw ((ao 0 L).map Prod.snd)) else 0

lemma r (p : ℤ × ℤ) (L : List (ℤ × ℤ)) :
    ao p L = (ao 0 L).map (p + ·) := by
  induction L generalizing p with
  | nil => simp [ao]
  | cons v L ih =>
    rw [ao, ao, ih (p + v), ih (0 + v)]
    simp [List.map_map, Function.comp_def, add_assoc]

lemma ai {m : ℕ} (v : ℤ × ℤ) (D : Fin m → ℤ × ℤ) (i : ℕ) (hi : i ≤ m) :
    ch (Fin.cons v D : Fin (m + 1) → ℤ × ℤ) (i + 1) = v + ch D i := by
  induction i with
  | zero =>
    have e : ch (Fin.cons v D : Fin (m + 1) → ℤ × ℤ) (0 + 1) =
        ch (Fin.cons v D : Fin (m + 1) → ℤ × ℤ) 0 +
          (if h : 0 < m + 1 then (Fin.cons v D : Fin (m + 1) → ℤ × ℤ) ⟨0, h⟩ else 0) := rfl
    rw [e, dif_pos (by omega)]
    have e2 : (Fin.cons v D : Fin (m + 1) → ℤ × ℤ) ⟨0, by omega⟩ = v :=
      Fin.cons_zero (α := fun _ => ℤ × ℤ) v D
    rw [e2]
    simp [ch]
  | succ i ih =>
    have e1 : ch (Fin.cons v D : Fin (m + 1) → ℤ × ℤ) (i + 1 + 1) =
        ch (Fin.cons v D : Fin (m + 1) → ℤ × ℤ) (i + 1) +
          (if h : i + 1 < m + 1 then (Fin.cons v D : Fin (m + 1) → ℤ × ℤ) ⟨i + 1, h⟩ else 0) := rfl
    have e2 : ch D (i + 1) = ch D i + (if h : i < m then D ⟨i, h⟩ else 0) := rfl
    rw [e1, e2, ih (by omega), dif_pos (by omega), dif_pos (by omega)]
    have e3 : (Fin.cons v D : Fin (m + 1) → ℤ × ℤ) ⟨i + 1, by omega⟩ = D ⟨i, by omega⟩ :=
      Fin.cons_succ (α := fun _ => ℤ × ℤ) v D ⟨i, by omega⟩
    rw [e3, add_assoc]

lemma ap : ∀ {m : ℕ} (D : Fin m → ℤ × ℤ), List.ofFn (pre D) = ao 0 (List.ofFn D)
  | 0, D => by simp [pre, ch, ao]
  | m + 1, D => by
    have hD : D = Fin.cons (D 0) (Fin.tail D) := (Fin.cons_self_tail D).symm
    have key : ∀ i : Fin (m + 1), pre D i.succ = D 0 + pre (Fin.tail D) i := by
      intro i
      show ch D (i.val + 1) = D 0 + ch (Fin.tail D) i.val
      conv_lhs => rw [hD]
      exact ai (D 0) (Fin.tail D) i.val (by omega)
    rw [List.ofFn_succ (f := pre D)]
    simp only [key]
    rw [show (List.ofFn fun i => D 0 + pre (Fin.tail D) i) =
        (List.ofFn (pre (Fin.tail D))).map (D 0 + ·) from List.map_ofFn.symm,
      ap (Fin.tail D), ← r, List.ofFn_succ (f := D), ao, zero_add]
    rfl

lemma K (l : List ℤ) (b : ℤ) : ∀ x ∈ l, x ≤ l.foldr max b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro x hx
    simp only [List.foldr_cons, le_max_iff]
    rcases List.mem_cons.1 hx with rfl | hx
    · left; exact le_rfl
    · right; exact ih x hx

lemma N (l : List ℤ) (b M : ℤ) (hb : b ≤ M) (h : ∀ x ∈ l, x ≤ M) :
    l.foldr max b ≤ M := by
  induction l with
  | nil => simpa using hb
  | cons a l ih =>
    simp only [List.foldr_cons, max_le_iff]
    exact ⟨h a (by simp), ih (fun x hx => h x (by simp [hx]))⟩

lemma O (l : List ℤ) (b : ℤ) : ∀ x ∈ l, l.foldr min b ≤ x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro x hx
    simp only [List.foldr_cons, min_le_iff]
    rcases List.mem_cons.1 hx with rfl | hx
    · left; exact le_rfl
    · right; exact ih x hx

lemma P (l : List ℤ) (b M : ℤ) (hb : M ≤ b) (h : ∀ x ∈ l, M ≤ x) :
    M ≤ l.foldr min b := by
  induction l with
  | nil => simpa using hb
  | cons a l ih =>
    simp only [List.foldr_cons, le_min_iff]
    exact ⟨h a (by simp), ih (fun x hx => h x (by simp [hx]))⟩

lemma aq {m : ℕ} (c : Fin (m + 1) → ℤ) (h0 : c 0 = 0) : cb c = lw (List.ofFn c) := by
  unfold cb lw
  have hmem : ∀ i, c i ∈ List.ofFn c := fun i => by rw [List.mem_ofFn]; exact ⟨i, rfl⟩
  have hmax : univ.sup' univ_nonempty c = (List.ofFn c).foldr max 0 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun i _ => K _ _ (c i) (hmem i))
    · apply N
      · rw [← h0]; exact Finset.le_sup' c (Finset.mem_univ 0)
      · intro x hx
        rw [List.mem_ofFn] at hx
        obtain ⟨i, rfl⟩ := hx
        exact Finset.le_sup' c (Finset.mem_univ i)
  have hmin : univ.inf' univ_nonempty c = (List.ofFn c).foldr min 0 := by
    apply le_antisymm
    · apply P
      · rw [← h0]; exact Finset.inf'_le c (Finset.mem_univ 0)
      · intro x hx
        rw [List.mem_ofFn] at hx
        obtain ⟨i, rfl⟩ := hx
        exact Finset.inf'_le c (Finset.mem_univ i)
    · exact Finset.le_inf' _ _ (fun i _ => O _ _ (c i) (hmem i))
  rw [hmax, hmin]

lemma ba {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) {m : ℕ} (D : Fin m → ℤ × ℤ) :
    cm φ (List.ofFn D) = if Function.Injective (pre D) then φ (wX D) (wY D) else 0 := by
  unfold cm wX wY
  rw [← ap, List.map_ofFn, List.map_ofFn,
    aq (fun i => (pre D i).1) (by simp [pre, ch]),
    aq (fun i => (pre D i).2) (by simp [pre, ch])]
  by_cases h : Function.Injective (pre D)
  · rw [if_pos (List.nodup_ofFn.2 h), if_pos h]
    rfl
  · rw [if_neg (mt List.nodup_ofFn.1 h), if_neg h]

lemma V : moves.Nodup := by decide

lemma o {M : Type*} [AddCommMonoid M] (l : List (ℤ × ℤ))
    (g : ℤ × ℤ → List (List (ℤ × ℤ))) (F : List (ℤ × ℤ) → M) :
    ((l.flatMap g).map F).sum = (l.map (fun v => ((g v).map F).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

lemma ar {M : Type*} [AddCommMonoid M] : ∀ (m : ℕ) (F : List (ℤ × ℤ) → M),
    ∑ D ∈ Fintype.piFinset (fun _ : Fin m => moves.toFinset), F (List.ofFn D) =
      ((cl m).map F).sum
  | 0, F => by rw [U]; simp [cl]
  | m + 1, F => by
    rw [T]
    have e : ∀ v, ∑ D ∈ Fintype.piFinset (fun _ : Fin m => moves.toFinset),
        F (List.ofFn (Fin.cons v D : Fin (m + 1) → ℤ × ℤ)) =
          ((cl m).map (fun L => F (v :: L))).sum := by
      intro v
      rw [← ar m (fun L => F (v :: L))]
      refine Finset.sum_congr rfl (fun D _ => ?_)
      simp [List.ofFn_succ]
    simp only [e]
    rw [List.sum_toFinset _ V, cl, o]
    simp [List.map_map, Function.comp_def]

/-- A statistic summed over the self-avoiding sequences, as a list computation. -/
lemma W {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) :
    ∑ D ∈ SA, φ (wX D) (wY D) = ((cl 9).map (cm φ)).sum := by
  rw [SA, Finset.sum_filter, ← ar]
  exact Finset.sum_congr rfl (fun D _ => (ba φ D).symm)

/-! ## Depth-first enumeration: only the self-avoiding walks are visited -/

/-- The squares visited after following the moves `L` from the head of `vis`, most recent first. -/
def ext : List (ℤ × ℤ) → List (ℤ × ℤ) → List (ℤ × ℤ)
  | vis, [] => vis
  | vis, v :: L => ext ((vis.headD 0 + v) :: vis) L

/-- The summand of `φ` for the continuation `L` of the visited squares `vis`. -/
def cc {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (vis L : List (ℤ × ℤ)) : M :=
  if (ext vis L).Nodup then
    φ (lw ((ext vis L).map Prod.fst)) (lw ((ext vis L).map Prod.snd)) else 0

/-- Depth-first sum of `φ (w, h)` over the self-avoiding continuations by `m` moves of the visited
squares `vis` (most recent first); a branch stops at its first repeated square. -/
def dfs {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) : ℕ → List (ℤ × ℤ) → M
  | 0, vis => φ (lw (vis.map Prod.fst)) (lw (vis.map Prod.snd))
  | m + 1, vis => (moves.map (fun v =>
      if vis.headD 0 + v ∈ vis then 0 else dfs φ m ((vis.headD 0 + v) :: vis))).sum

lemma aa : ∀ (vis L : List (ℤ × ℤ)), ∃ l, ext vis L = l ++ vis
  | vis, [] => ⟨[], rfl⟩
  | vis, v :: L => by
    obtain ⟨l, hl⟩ := aa ((vis.headD 0 + v) :: vis) L
    exact ⟨l ++ [vis.headD 0 + v], by rw [ext, hl, List.append_assoc, List.singleton_append]⟩

lemma bm {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) :
    ∀ (m : ℕ) (vis : List (ℤ × ℤ)), vis.Nodup → dfs φ m vis = ((cl m).map (cc φ vis)).sum
  | 0, vis, h => by simp [dfs, cl, cc, ext, h]
  | m + 1, vis, h => by
    rw [dfs, cl, o]
    simp only [List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro v _
    have e : ∀ L, cc φ vis (v :: L) = cc φ ((vis.headD 0 + v) :: vis) L := fun L => rfl
    simp only [e]
    by_cases hm : vis.headD 0 + v ∈ vis
    · rw [if_pos hm]
      symm
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨L, _, rfl⟩ := List.mem_map.1 hx
      unfold cc
      rw [if_neg]
      obtain ⟨l, hl⟩ := aa ((vis.headD 0 + v) :: vis) L
      rw [hl]
      intro hn
      exact (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1 hm
    · rw [if_neg hm]
      exact bm φ m _ (List.nodup_cons.2 ⟨hm, h⟩)

lemma au : ∀ (p : ℤ × ℤ) (vis L : List (ℤ × ℤ)),
    ext (p :: vis) L = (ao p L).reverse ++ vis
  | p, vis, [] => by simp [ext, ao]
  | p, vis, v :: L => by
    rw [ext, List.headD_cons, au (p + v) (p :: vis) L, ao, List.reverse_cons,
      List.append_assoc]
    rfl

lemma u (l : List ℤ) (b : ℤ) : b ≤ l.foldr max b := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact le_trans ih (le_max_right _ _)

lemma E (l : List ℤ) (b : ℤ) : l.foldr min b ≤ b := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact le_trans (min_le_right _ _) ih

lemma ab (l : List ℤ) : lw l.reverse = lw l := by
  unfold lw
  have h1 : l.reverse.foldr max 0 = l.foldr max 0 := le_antisymm
    (N l.reverse 0 _ (u l 0)
      (fun x hx => K l 0 x (List.mem_reverse.1 hx)))
    (N l 0 _ (u l.reverse 0)
      (fun x hx => K l.reverse 0 x (List.mem_reverse.2 hx)))
  have h2 : l.reverse.foldr min 0 = l.foldr min 0 := le_antisymm
    (P l 0 _ (E l.reverse 0)
      (fun x hx => O l.reverse 0 x (List.mem_reverse.2 hx)))
    (P l.reverse 0 _ (E l 0)
      (fun x hx => O l 0 x (List.mem_reverse.1 hx)))
  rw [h1, h2]

lemma G (f : ℤ × ℤ → ℤ) (l : List (ℤ × ℤ)) : lw (l.reverse.map f) = lw (l.map f) := by
  rw [show l.reverse.map f = (l.map f).reverse by simp, ab]

lemma H {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (L : List (ℤ × ℤ)) :
    cm φ L = cc φ [0] L := by
  unfold cm cc
  rw [au, List.append_nil, G, G]
  simp only [List.nodup_reverse]

/-- The least and greatest column and row of `vis` together with the origin. -/
def box (vis : List (ℤ × ℤ)) : ℤ × ℤ × ℤ × ℤ :=
  ((vis.map Prod.fst).foldr min 0, (vis.map Prod.fst).foldr max 0,
    (vis.map Prod.snd).foldr min 0, (vis.map Prod.snd).foldr max 0)

/-- `dfs` with the bounding box `b` of `vis` carried along instead of recomputed at the end. -/
def cn {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) :
    ℕ → List (ℤ × ℤ) → ℤ × ℤ × ℤ × ℤ → M
  | 0, _, b => φ (b.2.1 - b.1).toNat (b.2.2.2 - b.2.2.1).toNat
  | m + 1, vis, b => (moves.map (fun v =>
      if vis.headD 0 + v ∈ vis then 0 else
        cn φ m ((vis.headD 0 + v) :: vis)
          (min (vis.headD 0 + v).1 b.1, max (vis.headD 0 + v).1 b.2.1,
            min (vis.headD 0 + v).2 b.2.2.1, max (vis.headD 0 + v).2 b.2.2.2))).sum

lemma bb {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) :
    ∀ (m : ℕ) (vis : List (ℤ × ℤ)), cn φ m vis (box vis) = dfs φ m vis
  | 0, vis => rfl
  | m + 1, vis => by
    rw [cn, dfs]
    congr 1
    apply List.map_congr_left
    intro v _
    split_ifs
    · rfl
    · exact bb φ m _

/-! ## The same search on natural coordinates with the origin at `(B, B)` -/

/-- A move as the natural numbers to add and to subtract in each coordinate. -/
def aj (v : ℤ × ℤ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((v.1.toNat, v.2.toNat), ((-v.1).toNat, (-v.2).toNat))

def bn : List ((ℕ × ℕ) × (ℕ × ℕ)) := moves.map aj

/-- One move from `p` in natural coordinates. -/
def cd (p : ℕ × ℕ) (mv : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (p.1 + mv.1.1 - mv.2.1, p.2 + mv.1.2 - mv.2.2)

/-- `cn` in natural coordinates. -/
def co {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (B : ℕ) :
    ℕ → List (ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ → M
  | 0, _, b => φ (b.2.1 - b.1) (b.2.2.2 - b.2.2.1)
  | m + 1, vis, b => (bn.map (fun mv =>
      if cd (vis.headD (B, B)) mv ∈ vis then 0 else
        co φ B m (cd (vis.headD (B, B)) mv :: vis)
          (min (cd (vis.headD (B, B)) mv).1 b.1, max (cd (vis.headD (B, B)) mv).1 b.2.1,
            min (cd (vis.headD (B, B)) mv).2 b.2.2.1,
            max (cd (vis.headD (B, B)) mv).2 b.2.2.2))).sum

/-- Natural coordinates back to integer coordinates. -/
def bc (B : ℕ) (p : ℕ × ℕ) : ℤ × ℤ := ((p.1 : ℤ) - B, (p.2 : ℤ) - B)

def av (B : ℕ) (b : ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ × ℤ :=
  ((b.1 : ℤ) - B, (b.2.1 : ℤ) - B, (b.2.2.1 : ℤ) - B, (b.2.2.2 : ℤ) - B)

lemma d (B : ℕ) : Function.Injective (bc B) := by
  intro p q h
  simp only [bc, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

lemma ak : ∀ mv ∈ bn, mv.2.1 ≤ 2 ∧ mv.2.2 ≤ 2 := by decide

lemma Q (B : ℕ) (p : ℕ × ℕ) (v : ℤ × ℤ) (h1 : (aj v).2.1 ≤ p.1)
    (h2 : (aj v).2.2 ≤ p.2) : bc B (cd p (aj v)) = bc B p + v := by
  obtain ⟨x, y⟩ := v
  obtain ⟨a, c⟩ := p
  simp only [aj, cd, bc] at h1 h2 ⊢
  have ex := Int.toNat_sub_toNat_neg x
  have ey := Int.toNat_sub_toNat_neg y
  refine Prod.ext ?_ ?_
  · show ((a + x.toNat - (-x).toNat : ℕ) : ℤ) - B = ((a : ℤ) - B) + x
    push_cast [Nat.cast_sub (show (-x).toNat ≤ a + x.toNat by omega)]
    linarith
  · show ((c + y.toNat - (-y).toNat : ℕ) : ℤ) - B = ((c : ℤ) - B) + y
    push_cast [Nat.cast_sub (show (-y).toNat ≤ c + y.toNat by omega)]
    linarith

lemma J (B : ℕ) (vis : List (ℕ × ℕ)) :
    (vis.map (bc B)).headD 0 = bc B (vis.headD (B, B)) := by
  cases vis with
  | nil => ext <;> simp [bc]
  | cons p vis => rfl

lemma bd {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (B : ℕ) :
    ∀ (m : ℕ) (vis : List (ℕ × ℕ)) (b : ℕ × ℕ × ℕ × ℕ),
      2 * m ≤ (vis.headD (B, B)).1 → 2 * m ≤ (vis.headD (B, B)).2 → b.1 ≤ b.2.1 →
      b.2.2.1 ≤ b.2.2.2 → co φ B m vis b = cn φ m (vis.map (bc B)) (av B b)
  | 0, vis, b, _, _, h3, h4 => by
    have e1 : ((b.2.1 : ℤ) - B - ((b.1 : ℤ) - B)).toNat = b.2.1 - b.1 := by
      rw [show (b.2.1 : ℤ) - B - ((b.1 : ℤ) - B) = ((b.2.1 - b.1 : ℕ) : ℤ) by
        push_cast [Nat.cast_sub h3]; ring]
      exact Int.toNat_natCast _
    have e2 : ((b.2.2.2 : ℤ) - B - ((b.2.2.1 : ℤ) - B)).toNat = b.2.2.2 - b.2.2.1 := by
      rw [show (b.2.2.2 : ℤ) - B - ((b.2.2.1 : ℤ) - B) = ((b.2.2.2 - b.2.2.1 : ℕ) : ℤ) by
        push_cast [Nat.cast_sub h4]; ring]
      exact Int.toNat_natCast _
    simp only [co, cn, av]
    rw [e1, e2]
  | m + 1, vis, b, h1, h2, h3, h4 => by
    rw [co, cn, bn, List.map_map]
    congr 1
    apply List.map_congr_left
    intro v hv
    have hle := ak (aj v) (List.mem_map_of_mem hv)
    have hs := Q B (vis.headD (B, B)) v (by omega) (by omega)
    simp only [Function.comp_apply]
    rw [J, ← hs]
    by_cases hq : cd (vis.headD (B, B)) (aj v) ∈ vis
    · rw [if_pos hq, if_pos (List.mem_map_of_mem hq)]
    · rw [if_neg hq, if_neg (fun h => hq ((List.mem_map_of_injective (d B)).1 h))]
      have hq1 : (cd (vis.headD (B, B)) (aj v)).1 =
          (vis.headD (B, B)).1 + (aj v).1.1 - (aj v).2.1 := rfl
      have hq2 : (cd (vis.headD (B, B)) (aj v)).2 =
          (vis.headD (B, B)).2 + (aj v).1.2 - (aj v).2.2 := rfl
      rw [bd φ B m _ _ (by simp only [List.headD_cons]; omega)
        (by simp only [List.headD_cons]; omega) (by simp only; omega) (by simp only; omega)]
      simp only [List.map_cons, av, bc, Nat.cast_min, Nat.cast_max, min_sub_sub_right,
        max_sub_sub_right]

/-! ## The search the kernel evaluates: recursors and `Nat.beq` instead of instances

The kernel's memory grows with the terms it builds; integer pairs compared through the
decidability instances cost about four times as much as natural pairs compared by `Nat.beq`. -/

def cp (q : ℕ × ℕ) (l : List (ℕ × ℕ)) : Bool :=
  List.rec false (fun p _ ih => (Nat.beq q.1 p.1 && Nat.beq q.2 p.2) || ih) l

def cq {M : Type*} [AddCommMonoid M] (f : (ℕ × ℕ) × (ℕ × ℕ) → M)
    (l : List ((ℕ × ℕ) × (ℕ × ℕ))) : M :=
  List.rec 0 (fun v _ ih => f v + ih) l

def cr (a b : ℕ) : ℕ := bif Nat.ble a b then a else b

def cs (a b : ℕ) : ℕ := bif Nat.ble a b then b else a

/-- `co` by the recursors. -/
def ce {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (B m : ℕ) :
    List (ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ → M :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ → M)
    (fun _ b => φ (b.2.1 - b.1) (b.2.2.2 - b.2.2.1))
    (fun _ ih vis b => cq (fun mv =>
      bif cp (cd (vis.headD (B, B)) mv) vis then 0 else
        ih (cd (vis.headD (B, B)) mv :: vis)
          (cr (cd (vis.headD (B, B)) mv).1 b.1, cs (cd (vis.headD (B, B)) mv).1 b.2.1,
            cr (cd (vis.headD (B, B)) mv).2 b.2.2.1,
            cs (cd (vis.headD (B, B)) mv).2 b.2.2.2)) bn)
    m

lemma be {M : Type*} [AddCommMonoid M] (f : (ℕ × ℕ) × (ℕ × ℕ) → M) :
    ∀ l : List ((ℕ × ℕ) × (ℕ × ℕ)), cq f l = (l.map f).sum
  | [] => rfl
  | v :: l => by
    show f v + cq f l = (List.map f (v :: l)).sum
    rw [be f l, List.map_cons, List.sum_cons]

lemma bf (q : ℕ × ℕ) : ∀ l : List (ℕ × ℕ), cp q l = decide (q ∈ l)
  | [] => by simp [cp]
  | p :: l => by
    show ((Nat.beq q.1 p.1 && Nat.beq q.2 p.2) || cp q l) = decide (q ∈ p :: l)
    rw [bf q l]
    apply Bool.eq_iff_iff.2
    simp [Prod.ext_iff]

lemma bg (a b : ℕ) : cr a b = min a b := by
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; exact Bool.noConfusion h
    simp only [cr, h, cond_false]
    omega
  · have := Nat.le_of_ble_eq_true h
    simp only [cr, h, cond_true]
    omega

lemma bh (a b : ℕ) : cs a b = max a b := by
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; exact Bool.noConfusion h
    simp only [cs, h, cond_false]
    omega
  · have := Nat.le_of_ble_eq_true h
    simp only [cs, h, cond_true]
    omega

lemma ac {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (B m : ℕ) (vis : List (ℕ × ℕ))
    (b : ℕ × ℕ × ℕ × ℕ) : ce φ B (m + 1) vis b = cq (fun mv =>
      bif cp (cd (vis.headD (B, B)) mv) vis then 0 else
        ce φ B m (cd (vis.headD (B, B)) mv :: vis)
          (cr (cd (vis.headD (B, B)) mv).1 b.1, cs (cd (vis.headD (B, B)) mv).1 b.2.1,
            cr (cd (vis.headD (B, B)) mv).2 b.2.2.1,
            cs (cd (vis.headD (B, B)) mv).2 b.2.2.2)) bn := rfl

lemma aw {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (B : ℕ) :
    ∀ (m : ℕ) (vis : List (ℕ × ℕ)) (b : ℕ × ℕ × ℕ × ℕ), ce φ B m vis b = co φ B m vis b
  | 0, vis, b => rfl
  | m + 1, vis, b => by
    rw [ac, be, co]
    congr 1
    apply List.map_congr_left
    intro mv _
    simp only [bf, bg, bh, Bool.cond_decide]
    split_ifs
    · rfl
    · exact aw φ B m _ _

/-- The sum over the move lists, as the search that the kernel evaluates. -/
lemma R {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (m : ℕ) :
    ((cl m).map (cm φ)).sum =
      ce φ (2 * m) m [(2 * m, 2 * m)] (2 * m, 2 * m, 2 * m, 2 * m) := by
  rw [aw, bd φ (2 * m) m _ _ le_rfl le_rfl le_rfl le_rfl]
  have e1 : [(2 * m, 2 * m)].map (bc (2 * m)) = [0] := by simp [bc]
  have e2 : av (2 * m) (2 * m, 2 * m, 2 * m, 2 * m) = box [0] := by simp [av, box]
  rw [e1, e2, bb, bm φ m [0] (List.nodup_singleton _)]
  congr 1
  exact List.map_congr_left (fun L _ => H φ L)

/-! The statistics needed, all in one pass over the walks: the count, the sums of w + h and
w h, the number of walks wider than the bound, and the cg values. -/

def ct (w h : ℕ) : ((((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) × (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ))) :=
  ((((1, w + h), w * h), ((if 9 < w ∨ 9 < h then 1 else 0, (1 - w) * (1 - h)), (2 - w) * (2 - h))), ((((3 - w) * (3 - h), (4 - w) * (4 - h)), (5 - w) * (5 - h)), (((6 - w) * (6 - h), (7 - w) * (7 - h)), (8 - w) * (8 - h))))

lemma cf : ∑ D ∈ SA, ct (wX D) (wY D) =
    ((((8911, 82691), 181756), ((0, 0), 0)), (((0, 280), 3792), ((17052, 44464), 92628))) := by
  rw [W, R]
  decide +kernel

lemma bi : SA.card = 8911 := by
  have h := congrArg (fun p => p.1.1.1.1) cf
  simp only [Prod.fst_sum, Prod.snd_sum, ct] at h
  rw [Finset.card_eq_sum_ones]
  exact h

lemma bo : ∑ D ∈ SA, (wX D + wY D) = 82691 := by
  have h := congrArg (fun p => p.1.1.1.2) cf
  simp only [Prod.fst_sum, Prod.snd_sum, ct] at h
  exact h

lemma bj : ∑ D ∈ SA, wX D * wY D = 181756 := by
  have h := congrArg (fun p => p.1.1.2) cf
  simp only [Prod.fst_sum, Prod.snd_sum, ct] at h
  exact h

lemma bp : ∀ D ∈ SA, wX D ≤ 9 ∧ wY D ≤ 9 := by
  have h : ∑ D ∈ SA, (if 9 < wX D ∨ 9 < wY D then 1 else 0) = 0 := by
    have h := congrArg (fun p => p.1.2.1.1) cf
    simp only [Prod.fst_sum, Prod.snd_sum, ct] at h
    exact h
  intro D hD
  have := (Finset.sum_eq_zero_iff.1 h) D hD
  by_cases hc : 9 < wX D ∨ 9 < wY D
  · rw [if_pos hc] at this; exact absurd this one_ne_zero
  · omega

/-- The al, for n ≥ 9. -/
theorem al (n : ℕ) (hn : 9 ≤ n) : (a n : ℤ) = 8911 * n ^ 2 - 82691 * n + 181756 := by
  rw [Z, Nat.cast_sum]
  have e : ∀ D ∈ SA, (((n - wX D) * (n - wY D) : ℕ) : ℤ) =
      (n : ℤ) ^ 2 - ((wX D + wY D : ℕ) : ℤ) * n + ((wX D * wY D : ℕ) : ℤ) := by
    intro D hD
    have := bp D hD
    push_cast [Nat.cast_sub (show wX D ≤ n by omega), Nat.cast_sub (show wY D ≤ n by omega)]
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    ← Finset.sum_mul, bi]
  have h1 : ∑ D ∈ SA, ((wX D + wY D : ℕ) : ℤ) = 82691 := by exact_mod_cast bo
  have h2 : ∑ D ∈ SA, ((wX D * wY D : ℕ) : ℤ) = 181756 := by exact_mod_cast bj
  rw [h1, h2]
  simp

/-- The values below the al range, computed in the kernel. -/
lemma bq (n : ℕ) : a n = ((cl 9).map (cm (fun w h => (n - w) * (n - h)))).sum := by
  rw [Z]
  exact W (fun w h => (n - w) * (n - h))

lemma br : a 1 = 0 := by
  have h := congrArg (fun p => p.1.2.1.2) cf
  simp only [Prod.fst_sum, Prod.snd_sum, ct] at h
  rw [Z]
  exact h

lemma bs : a 2 = 0 := by
  have h := congrArg (fun p => p.1.2.2) cf
  simp only [Prod.fst_sum, Prod.snd_sum, ct] at h
  rw [Z]
  exact h

lemma bt : a 3 = 0 := by
  have h := congrArg (fun p => p.2.1.1.1) cf
  simp only [Prod.fst_sum, Prod.snd_sum, ct] at h
  rw [Z]
  exact h

lemma bu : a 4 = 280 := by
  have h := congrArg (fun p => p.2.1.1.2) cf
  simp only [Prod.fst_sum, Prod.snd_sum, ct] at h
  rw [Z]
  exact h

lemma bv : a 5 = 3792 := by
  have h := congrArg (fun p => p.2.1.2) cf
  simp only [Prod.fst_sum, Prod.snd_sum, ct] at h
  rw [Z]
  exact h

lemma bw : a 6 = 17052 := by
  have h := congrArg (fun p => p.2.2.1.1) cf
  simp only [Prod.fst_sum, Prod.snd_sum, ct] at h
  rw [Z]
  exact h

lemma bx : a 7 = 44464 := by
  have h := congrArg (fun p => p.2.2.1.2) cf
  simp only [Prod.fst_sum, Prod.snd_sum, ct] at h
  rw [Z]
  exact h

lemma bz : a 8 = 92628 := by
  have h := congrArg (fun p => p.2.2.2) cf
  simp only [Prod.fst_sum, Prod.snd_sum, ct] at h
  rw [Z]
  exact h

theorem cg : a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 280 ∧ a 5 = 3792 ∧ a 6 = 17052 ∧ a 7 = 44464 ∧ a 8 = 92628 :=
  ⟨br, bs, bt, bu, bv, bw, bx, bz⟩

theorem ca : a 0 = 0 := by
  rw [Z]
  apply Finset.sum_eq_zero
  intro D _
  simp

theorem cu : (a 0 : ℤ) = 0 ∧ (a 1 : ℤ) = 0 ∧ (a 2 : ℤ) = 0 ∧ (a 3 : ℤ) = 0 ∧ (a 4 : ℤ) = 280 ∧ (a 5 : ℤ) = 3792 ∧ (a 6 : ℤ) = 17052 ∧ (a 7 : ℤ) = 44464 ∧ (a 8 : ℤ) = 92628 ∧ (a 9 : ℤ) = 159328 ∧ (a 10 : ℤ) = 245946 ∧ (a 11 : ℤ) = 350386 ∧ (a 12 : ℤ) = 472648 := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := cg
  exact ⟨by rw [ca]; norm_num,
    by rw [s1]; norm_num,
    by rw [s2]; norm_num,
    by rw [s3]; norm_num,
    by rw [s4]; norm_num,
    by rw [s5]; norm_num,
    by rw [s6]; norm_num,
    by rw [s7]; norm_num,
    by rw [s8]; norm_num,
    by rw [al 9 (by norm_num)]; norm_num,
    by rw [al 10 (by norm_num)]; norm_num,
    by rw [al 11 (by norm_num)]; norm_num,
    by rw [al 12 (by norm_num)]; norm_num⟩

/-- Hardin's empirical al, for n > 8. -/
theorem ad (n : ℕ) (hn : 8 < n) : (a n : ℤ) = 8911 * n ^ 2 - 82691 * n + 181756 := by
  exact al n (by omega)

/-- Barker's ae, for n > 11. -/
theorem ae (n : ℕ) (hn : 11 < n) :
    (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
  rcases Nat.lt_or_ge n 12 with h | h
  · omega
  rw [al n (by omega), al (n - 1) (by omega), al (n - 2) (by omega),
    al (n - 3) (by omega)]
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega)]
  ring

open PowerSeries in
/-- Barker's g.f., with a(0) = 0 for the empty board. -/
theorem gf : mk (fun n => (a n : ℤ)) * (1 - X) ^ 3 = 2 * X ^ 4 * (140 + 1476 * X + 3258 * X ^ 2 + 2202 * X ^ 3 + 3300 * X ^ 4 - 1108 * X ^ 5 + 691 * X ^ 6 - 1048 * X ^ 7) := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12⟩ := cu
  set A : PowerSeries ℤ := mk (fun n => (a n : ℤ)) with hA
  have h3 : (C (3 : ℤ) : PowerSeries ℤ) = 3 := map_ofNat C 3
  have hD : A * (1 - X) ^ 3 = A - C 3 * (A * X ^ 1) + C 3 * (A * X ^ 2) - A * X ^ 3 := by
    rw [h3]; ring
  have hN : (2 * X ^ 4 * (140 + 1476 * X + 3258 * X ^ 2 + 2202 * X ^ 3 + 3300 * X ^ 4 - 1108 * X ^ 5 + 691 * X ^ 6 - 1048 * X ^ 7) : PowerSeries ℤ) =
      C 280 * X ^ 4 + C 2952 * X ^ 5 + C 6516 * X ^ 6 + C 4404 * X ^ 7 + C 6600 * X ^ 8 - C 2216 * X ^ 9 + C 1382 * X ^ 10 - C 2096 * X ^ 11 := by
    simp only [map_ofNat]; ring
  rw [hD, hN]
  ext n
  simp only [map_sub, map_add, map_neg, coeff_C_mul, coeff_mul_X_pow', hA, coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 13 with h | h
  · interval_cases n <;>
      simp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, coeff_C, pow_zero, Nat.zero_le, Nat.sub_zero, Nat.sub_self, if_true, if_false] <;> norm_num
  · have hq : (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
      rw [al n (by omega), al (n - 1) (by omega), al (n - 2) (by omega),
        al (n - 3) (by omega)]
      push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
        Nat.cast_sub (show 3 ≤ n by omega)]
      ring
    simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show n ≠ 4 by omega, show 4 ≤ n by omega, show n - 4 ≠ 0 by omega, show n ≠ 5 by omega, show 5 ≤ n by omega, show n - 5 ≠ 0 by omega, show n ≠ 6 by omega, show 6 ≤ n by omega, show n - 6 ≠ 0 by omega, show n ≠ 7 by omega, show 7 ≤ n by omega, show n - 7 ≠ 0 by omega, show n ≠ 8 by omega, show 8 ≤ n by omega, show n - 8 ≠ 0 by omega, show n ≠ 9 by omega, show 9 ≤ n by omega, show n - 9 ≠ 0 by omega, show n ≠ 10 by omega, show 10 ≤ n by omega, show n - 10 ≠ 0 by omega, show n ≠ 11 by omega, show 11 ≤ n by omega, show n - 11 ≠ 0 by omega, coeff_C, if_true, if_false]
    linear_combination hq

/-- Controls: the entry's terms a(1..12). -/
theorem ax : a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 280 ∧ a 5 = 3792 ∧ a 6 = 17052 ∧ a 7 = 44464 ∧ a 8 = 92628 ∧ a 9 = 159328 ∧ a 10 = 245946 ∧ a 11 = 350386 ∧ a 12 = 472648 := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12⟩ := cu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Hardin's al and Barker's conjectures. -/
theorem conjecture :
    (∀ n : ℕ, 8 < n → (a n : ℤ) = 8911 * n ^ 2 - 82691 * n + 181756) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) * (1 - PowerSeries.X) ^ 3 = 2 * PowerSeries.X ^ 4 * (140 + 1476 * PowerSeries.X + 3258 * PowerSeries.X ^ 2 + 2202 * PowerSeries.X ^ 3 + 3300 * PowerSeries.X ^ 4 - 1108 * PowerSeries.X ^ 5 + 691 * PowerSeries.X ^ 6 - 1048 * PowerSeries.X ^ 7) ∧
    (∀ n : ℕ, 11 < n → (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)) :=
  ⟨ad, gf, ae⟩

end OMA.S_oeis_a187384

theorem OMA.solution : type_of% @OMA.S_oeis_a187384.main :=
  OMA.S_oeis_a187384.conjecture
