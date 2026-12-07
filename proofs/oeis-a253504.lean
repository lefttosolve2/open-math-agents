import OMAStatements.S_oeis_a253504
import Mathlib

section
open OMA.S_oeis_a253504 PowerSeries

private abbrev Row := Fin 4 → Fin 2
private def D2 (p q : Row) (j : ℕ) (hj : j < 3) : ℤ :=
  max ((p ⟨j, by omega⟩).val : ℤ) ((q ⟨j + 1, by omega⟩).val : ℤ) - min ((p ⟨j + 1, by omega⟩).val : ℤ) ((q ⟨j, by omega⟩).val : ℤ)
private def D3 (p q r : Row) (j : ℕ) (hj : j < 2) : ℤ :=
  max (max ((p ⟨j, by omega⟩).val : ℤ) ((q ⟨j + 1, by omega⟩).val : ℤ)) ((r ⟨j + 2, by omega⟩).val : ℤ) -
    min (min ((p ⟨j + 2, by omega⟩).val : ℤ) ((q ⟨j + 1, by omega⟩).val : ℤ)) ((r ⟨j, by omega⟩).val : ℤ)

private def H2 (p q : Row) : Prop := D2 p q 0 (by omega) ≤ D2 p q 1 (by omega) ∧ D2 p q 1 (by omega) ≤ D2 p q 2 (by omega)
private def V2 (p q r : Row) : Prop := D2 p q 0 (by omega) ≤ D2 q r 0 (by omega) ∧ D2 p q 1 (by omega) ≤ D2 q r 1 (by omega) ∧ D2 p q 2 (by omega) ≤ D2 q r 2 (by omega)
private def H3 (p q r : Row) : Prop := D3 p q r 0 (by omega) ≤ D3 p q r 1 (by omega)
private def V3 (p q r s : Row) : Prop := D3 p q r 0 (by omega) ≤ D3 q r s 0 (by omega) ∧ D3 p q r 1 (by omega) ≤ D3 q r s 1 (by omega)

private def start (p q r : Row) : Prop := H2 p q ∧ H2 q r ∧ V2 p q r ∧ H3 p q r
private instance (p q r : Row) : Decidable (start p q r) := by unfold start H2 V2 H3; infer_instance
private def next (p q r s : Row) : Prop := H2 r s ∧ V2 q r s ∧ H3 q r s ∧ V3 p q r s
private instance (p q r s : Row) : Decidable (next p q r s) := by unfold next H2 V2 H3 V3; infer_instance

private theorem hor2_iff {m : ℕ} (x : Fin (m + 1) → Row) : Horizontal2 x ↔ ∀ i : Fin m, H2 (x i.castSucc) (x i.succ) :=
  ⟨fun h i => ⟨h i.castSucc i.succ (by simp) 0 1 2 rfl rfl, h i.castSucc i.succ (by simp) 1 2 3 rfl rfl⟩,
   fun h i i' hi j j' j'' hj hj' => by
    have hlt : i.val < m := by omega
    have hh := h ⟨i.val, hlt⟩
    rw [← (Fin.ext rfl : i = (⟨i.val, hlt⟩ : Fin m).castSucc), ← (Fin.ext (by simp [hi]) : i' = (⟨i.val, hlt⟩ : Fin m).succ)] at hh
    have h1 : j.val < 2 := by omega
    interval_cases hj0 : j.val
    · obtain rfl : j = 0 := Fin.ext hj0; obtain rfl : j' = 1 := Fin.ext (by omega); obtain rfl : j'' = 2 := Fin.ext (by omega); exact hh.1
    · obtain rfl : j = 1 := Fin.ext hj0; obtain rfl : j' = 2 := Fin.ext (by omega); obtain rfl : j'' = 3 := Fin.ext (by omega); exact hh.2⟩

private theorem vert2_iff {m : ℕ} (x : Fin (m + 2) → Row) : Vertical2 x ↔ ∀ i : Fin m, V2 (x i.castSucc.castSucc) (x i.castSucc.succ) (x i.succ.succ) :=
  ⟨fun h i => let hs j j' hj := h i.castSucc.castSucc i.castSucc.succ i.succ.succ (by simp) (by simp) j j' hj; ⟨hs 0 1 rfl, hs 1 2 rfl, hs 2 3 rfl⟩,
   fun h i i' i'' hi hi' j j' hj => by
    have hlt : i.val < m := by omega
    have hh := h ⟨i.val, hlt⟩
    rw [← (Fin.ext rfl : i = (⟨i.val, hlt⟩ : Fin m).castSucc.castSucc), ← (Fin.ext (by simp [hi]) : i' = (⟨i.val, hlt⟩ : Fin m).castSucc.succ),
      ← (Fin.ext (by simp [hi', hi]) : i'' = (⟨i.val, hlt⟩ : Fin m).succ.succ)] at hh
    have h1 : j.val < 3 := by omega
    interval_cases hj0 : j.val
    · obtain rfl : j = 0 := Fin.ext hj0; obtain rfl : j' = 1 := Fin.ext (by omega); exact hh.1
    · obtain rfl : j = 1 := Fin.ext hj0; obtain rfl : j' = 2 := Fin.ext (by omega); exact hh.2.1
    · obtain rfl : j = 2 := Fin.ext hj0; obtain rfl : j' = 3 := Fin.ext (by omega); exact hh.2.2⟩

private theorem hor3_iff {m : ℕ} (x : Fin (m + 2) → Row) : Horizontal3 x ↔ ∀ i : Fin m, H3 (x i.castSucc.castSucc) (x i.castSucc.succ) (x i.succ.succ) :=
  ⟨fun h i => h i.castSucc.castSucc i.castSucc.succ i.succ.succ (by simp) (by simp) 0 1 2 3 rfl rfl rfl,
   fun h i i' i'' hi hi' j j' j'' j''' hj hj' hj'' => by
    have hlt : i.val < m := by omega
    have hh := h ⟨i.val, hlt⟩
    rw [← (Fin.ext rfl : i = (⟨i.val, hlt⟩ : Fin m).castSucc.castSucc), ← (Fin.ext (by simp [hi]) : i' = (⟨i.val, hlt⟩ : Fin m).castSucc.succ),
      ← (Fin.ext (by simp [hi', hi]) : i'' = (⟨i.val, hlt⟩ : Fin m).succ.succ)] at hh
    obtain rfl : j = 0 := Fin.ext (by omega); obtain rfl : j' = 1 := Fin.ext (by omega)
    obtain rfl : j'' = 2 := Fin.ext (by omega); obtain rfl : j''' = 3 := Fin.ext (by omega); exact hh⟩

private theorem vert3_iff {m : ℕ} (x : Fin (m + 3) → Row) : Vertical3 x ↔ ∀ i : Fin m, V3 (x i.castSucc.castSucc.castSucc) (x i.castSucc.castSucc.succ) (x i.castSucc.succ.succ) (x i.succ.succ.succ) :=
  ⟨fun h i => let hs j j' j'' hj hj' := h i.castSucc.castSucc.castSucc i.castSucc.castSucc.succ i.castSucc.succ.succ i.succ.succ.succ (by simp) (by simp) (by simp) j j' j'' hj hj'; ⟨hs 0 1 2 rfl rfl, hs 1 2 3 rfl rfl⟩,
   fun h i i' i'' i''' hi hi' hi'' j j' j'' hj hj' => by
    have hlt : i.val < m := by omega
    have hh := h ⟨i.val, hlt⟩
    rw [← (Fin.ext rfl : i = (⟨i.val, hlt⟩ : Fin m).castSucc.castSucc.castSucc), ← (Fin.ext (by simp [hi]) : i' = (⟨i.val, hlt⟩ : Fin m).castSucc.castSucc.succ),
      ← (Fin.ext (by simp [hi', hi]) : i'' = (⟨i.val, hlt⟩ : Fin m).castSucc.succ.succ), ← (Fin.ext (by simp [hi'', hi', hi]) : i''' = (⟨i.val, hlt⟩ : Fin m).succ.succ.succ)] at hh
    have h1 : j.val < 2 := by omega
    interval_cases hj0 : j.val
    · obtain rfl : j = 0 := Fin.ext hj0; obtain rfl : j' = 1 := Fin.ext (by omega); obtain rfl : j'' = 2 := Fin.ext (by omega); exact hh.1
    · obtain rfl : j = 1 := Fin.ext hj0; obtain rfl : j' = 2 := Fin.ext (by omega); obtain rfl : j'' = 3 := Fin.ext (by omega); exact hh.2⟩

private def good {n : ℕ} (p q r : Row) (x : Fin n → Row) : Prop :=
  ∀ i : Fin n, let y : Fin (n + 3) → Row := Fin.cons p (Fin.cons q (Fin.cons r x))
    next (y i.castSucc.castSucc.castSucc) (y i.castSucc.castSucc.succ) (y i.castSucc.succ.succ) (x i)

private theorem array_iff {n : ℕ} (x : Fin (n + 3) → Row) :
    (Horizontal2 x ∧ Vertical2 x ∧ Horizontal3 x ∧ Vertical3 x) ↔ start (x 0) (x 1) (x 2) ∧ good (x 0) (x 1) (x 2) (fun i => x i.succ.succ.succ) := by
  have hrec : Fin.cons (x 0) (Fin.cons (x 1) (Fin.cons (x 2) (fun i : Fin n => x i.succ.succ.succ))) = x :=
    funext fun j => Fin.cases rfl (fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i) i) j
  simp only [hor2_iff, vert2_iff, hor3_iff, vert3_iff, good, hrec, next, start, Fin.forall_fin_succ]
  exact ⟨fun ⟨⟨a0, a1, a2⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, d⟩ => ⟨⟨a0, a1, b0, c0⟩, fun i => ⟨a2 i, b1 i, c1 i, d i⟩⟩,
    fun ⟨⟨a0, a1, b0, c0⟩, h⟩ => ⟨⟨a0, a1, fun i => (h i).1⟩, ⟨b0, fun i => (h i).2.1⟩, ⟨c0, fun i => (h i).2.2.1⟩, fun i => (h i).2.2.2⟩⟩

private theorem split_good {n : ℕ} (p q r : Row) (x : Fin (n + 1) → Row) :
    good p q r x ↔ next p q r (x 0) ∧ good q r (x 0) (fun i => x i.succ) := by
  simp only [good, Fin.forall_fin_succ]
  have he : Fin.cons (x 0) (fun i => x i.succ) = x := Fin.cons_self_tail _
  rw [he]; exact Iff.rfl

private abbrev Chain (n : ℕ) (p q r : Row) := {x : Fin n → Row // good p q r x}
private noncomputable instance (n : ℕ) (p q r : Row) : Fintype (Chain n p q r) := Fintype.ofFinite _
private abbrev Triple := {t : Row × Row × Row // start t.1 t.2.1 t.2.2}

private noncomputable def v (n : ℕ) (p q r : Row) : ℤ := Fintype.card (Chain n p q r)
private def step (f : Row → Row → Row → ℤ) (p q r : Row) : ℤ := ∑ s : {s : Row // next p q r s}, f q r s.val
private def total (f : Row → Row → Row → ℤ) : ℤ := ∑ t : Triple, f t.val.1 t.val.2.1 t.val.2.2

private theorem succ_v (n : ℕ) : v (n + 1) = step (v n) := funext fun p => funext fun q => funext fun r => by
  let e : Chain (n + 1) p q r ≃ (Σ s : {s : Row // next p q r s}, Chain n q r s.val) :=
    { toFun := fun x => let h := (split_good p q r x.val).mp x.property; ⟨⟨x.val 0, h.1⟩, ⟨fun i => x.val i.succ, h.2⟩⟩
      invFun := fun y => ⟨Fin.cons y.1.val y.2.val, (split_good _ _ _ _).mpr (by simpa only [Fin.cons_zero, Fin.cons_succ] using And.intro y.1.property y.2.property)⟩
      left_inv := fun _ => Subtype.ext (Fin.cons_self_tail _), right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  simp [step, v, Fintype.card_congr e, Fintype.card_sigma]

private theorem zero_v : v 0 = fun _ _ _ => 1 := funext fun p => funext fun q => funext fun r => by
  have : Unique (Chain 0 p q r) := ⟨⟨⟨Fin.elim0, fun i => i.elim0⟩⟩, fun _ => Subtype.ext (funext fun i => i.elim0)⟩
  simp [v]

private theorem value (n : ℕ) : (a (n + 1) : ℤ) = total (v n) := by
  let e : {x : Fin (n + 3) → Row // Horizontal2 x ∧ Vertical2 x ∧ Horizontal3 x ∧ Vertical3 x} ≃ (Σ t : Triple, Chain n t.val.1 t.val.2.1 t.val.2.2) :=
    { toFun := fun x => let h := (array_iff x.val).mp x.property; ⟨⟨(x.val 0, x.val 1, x.val 2), h.1⟩, ⟨fun i => x.val i.succ.succ.succ, h.2⟩⟩
      invFun := fun y => ⟨Fin.cons y.1.val.1 (Fin.cons y.1.val.2.1 (Fin.cons y.1.val.2.2 y.2.val)), (array_iff _).mpr ⟨y.1.property, y.2.property⟩⟩
      left_inv := fun _ => Subtype.ext <| funext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) j) i
      right_inv := fun ⟨⟨⟨_, _, _⟩, _⟩, ⟨_, _⟩⟩ => rfl }
  have h := Fintype.card_congr e; simp only [Fintype.card_sigma] at h
  unfold a total v; rw [← Fintype.card_subtype, h]; push_cast; rfl

private def code (r : Row) : Fin 16 := ⟨8 * (r 0).val + 4 * (r 1).val + 2 * (r 2).val + (r 3).val, by omega⟩
private def dec (i : Fin 16) : Row := fun j => ⟨(i.val / 2 ^ (3 - j.val)) % 2, Nat.mod_lt _ (by norm_num)⟩
private theorem code_dec : ∀ i : Fin 16, code (dec i) = i := by decide +kernel
private theorem dec_code : ∀ r : Row, dec (code r) = r := by decide +kernel

private abbrev Idx := Fin 16 × Fin 16 × Fin 16
private def ok (t : Idx) : Prop := start (dec t.1) (dec t.2.1) (dec t.2.2)
private instance (t : Idx) : Decidable (ok t) := by unfold ok; infer_instance

private theorem total_eq (f : Row → Row → Row → ℤ) : total f = ∑ t : Idx, if ok t then f (dec t.1) (dec t.2.1) (dec t.2.2) else 0 := by
  unfold total; rw [← Finset.sum_filter]
  let e : Triple ≃ {t : Idx // ok t} :=
    { toFun := fun t => ⟨(code t.val.1, code t.val.2.1, code t.val.2.2), by show start _ _ _; rw [dec_code, dec_code, dec_code]; exact t.property⟩
      invFun := fun t => ⟨(dec t.val.1, dec t.val.2.1, dec t.val.2.2), t.property⟩
      left_inv := fun _ => Subtype.ext (Prod.ext (dec_code _) (Prod.ext (dec_code _) (dec_code _)))
      right_inv := fun _ => Subtype.ext (Prod.ext (code_dec _) (Prod.ext (code_dec _) (code_dec _))) }
  rw [Fintype.sum_equiv e _ (fun t => f (dec t.val.1) (dec t.val.2.1) (dec t.val.2.2)) (fun t => by show f _ _ _ = f (dec (code _)) (dec (code _)) (dec (code _)); rw [dec_code, dec_code, dec_code])]
  exact (Finset.sum_subtype (Finset.univ.filter ok) (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) (fun t => f (dec t.1) (dec t.2.1) (dec t.2.2))).symm

private def stepC (f : Fin 16 → Fin 16 → Fin 16 → ℤ) (i j k : Fin 16) : ℤ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin 16 => next (dec i) (dec j) (dec k) (dec l)), f j k l

private theorem step_eq (f : Row → Row → Row → ℤ) (i j k : Fin 16) :
    step f (dec i) (dec j) (dec k) = stepC (fun a b c => f (dec a) (dec b) (dec c)) i j k := by
  unfold step stepC
  let e : {r : Row // next (dec i) (dec j) (dec k) r} ≃ {l : Fin 16 // next (dec i) (dec j) (dec k) (dec l)} :=
    { toFun := fun r => ⟨code r.val, by rw [dec_code]; exact r.property⟩
      invFun := fun l => ⟨dec l.val, l.property⟩
      left_inv := fun _ => Subtype.ext (dec_code _), right_inv := fun l => Subtype.ext (code_dec l.val) }
  rw [Fintype.sum_equiv e _ (fun l => f (dec j) (dec k) (dec l.val)) (fun r => by show f _ _ r.val = f _ _ (dec (code r.val)); rw [dec_code])]
  exact (Finset.sum_subtype (Finset.univ.filter fun l : Fin 16 => next (dec i) (dec j) (dec k) (dec l))
    (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) (fun l => f (dec j) (dec k) (dec l))).symm

private abbrev Tbl := List (List (List ℤ))
private def tGet (t : Tbl) (i j k : Fin 16) : ℤ := ((t.getD i.val []).getD j.val []).getD k.val 0
private def tOf (f : Fin 16 → Fin 16 → Fin 16 → ℤ) : Tbl :=
  (List.finRange 16).map fun i => (List.finRange 16).map fun j => (List.finRange 16).map fun k => f i j k
private def stepT (t : Tbl) : Tbl :=
  tOf fun i j k => if ok (i, j, k) then ((List.finRange 16).map fun l => if next (dec i) (dec j) (dec k) (dec l) then tGet t j k l else 0).sum else 0

private def T0 : Tbl := tOf fun _ _ _ => 1
private def T1 : Tbl := stepT T0
private def T2 : Tbl := stepT T1
private def T3 : Tbl := stepT T2
private def T4 : Tbl := stepT T3
private def T5 : Tbl := stepT T4
private def T6 : Tbl := stepT T5
private def T7 : Tbl := stepT T6
private def T8 : Tbl := stepT T7
private def T9 : Tbl := stepT T8
private def T : Fin 10 → Tbl := ![T0, T1, T2, T3, T4, T5, T6, T7, T8, T9]

private theorem tGet_tOf (f : Fin 16 → Fin 16 → Fin 16 → ℤ) (i j k : Fin 16) : tGet (tOf f) i j k = f i j k := by
  simp [tGet, tOf, List.getD_eq_getElem?_getD]

private theorem stepT_get (t : Tbl) (i j k : Fin 16) (h : ok (i, j, k)) : tGet (stepT t) i j k = stepC (tGet t) i j k := by
  rw [stepT, tGet_tOf, if_pos h, stepC, Finset.sum_filter]
  simpa [Finset.univ_eq_attach] using (Fin.sum_univ_def fun l : Fin 16 => if next (dec i) (dec j) (dec k) (dec l) then tGet t j k l else 0).symm

private theorem mem_succ {i j k l : Fin 16} (h : ok (i, j, k)) (hl : l ∈ Finset.univ.filter fun l : Fin 16 => next (dec i) (dec j) (dec k) (dec l)) : ok (j, k, l) :=
  let h' := (Finset.mem_filter.mp hl).2; ⟨h.2.1, h'.1, h'.2.1, h'.2.2.1⟩

private theorem initial_eq (k : Fin 10) : ∀ i j l : Fin 16, ok (i, j, l) → v k.val (dec i) (dec j) (dec l) = tGet (T k) i j l := by
  induction k using Fin.induction with
  | zero => intro i j l _; simp [zero_v, T, T0, tGet_tOf]
  | succ k ih =>
    intro i j l hijl
    have hst : T k.succ = stepT (T k.castSucc) := by fin_cases k <;> rfl
    rw [Fin.val_succ, succ_v, step_eq, hst, stepT_get _ i j l hijl]; unfold stepC
    exact Finset.sum_congr rfl fun m hm => ih j l m (mem_succ hijl hm)

private theorem differences (n : ℕ) : ∀ i j l : Fin 16, ok (i, j, l) →
    v (n + 9) (dec i) (dec j) (dec l) = 4 * v (n + 8) (dec i) (dec j) (dec l) - 6 * v (n + 7) (dec i) (dec j) (dec l) + 4 * v (n + 6) (dec i) (dec j) (dec l) - v (n + 5) (dec i) (dec j) (dec l) := by
  induction n with
  | zero =>
    intro i j l h
    rw [Nat.zero_add]
    change v (9 : Fin 10).val (dec i) (dec j) (dec l) =
      4 * v (8 : Fin 10).val (dec i) (dec j) (dec l) - 6 * v (7 : Fin 10).val (dec i) (dec j) (dec l) +
      4 * v (6 : Fin 10).val (dec i) (dec j) (dec l) - v (5 : Fin 10).val (dec i) (dec j) (dec l)
    rw [initial_eq 9 i j l h, initial_eq 8 i j l h, initial_eq 7 i j l h, initial_eq 6 i j l h, initial_eq 5 i j l h]
    revert i j l h; decide +kernel
  | succ n ih =>
    intro i j l h; change v ((n + 9) + 1) (dec i) (dec j) (dec l) = _
    rw [succ_v (n + 9), step_eq]; unfold stepC
    rw [Finset.sum_congr rfl fun m hm => ih j l m (mem_succ h hm)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have sv (t : ℕ) : (∑ m ∈ Finset.univ.filter (fun m : Fin 16 => next (dec i) (dec j) (dec l) (dec m)), v t (dec j) (dec l) (dec m)) = v (t + 1) (dec i) (dec j) (dec l) := by rw [succ_v, step_eq]; rfl
    simp only [sv]

private def tSum (t : Tbl) : ℤ :=
  ((List.finRange 16).map fun i => ((List.finRange 16).map fun j => ((List.finRange 16).map fun k => if ok (i, j, k) then tGet t i j k else 0).sum).sum).sum

private theorem init_val (k : Fin 10) : (a (k.val + 1) : ℤ) = tSum (T k) := by
  rw [value, total_eq, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  trans ∑ i : Fin 16, ∑ j : Fin 16, ∑ l : Fin 16, if ok (i, j, l) then tGet (T k) i j l else 0
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by split_ifs with h; exact initial_eq k i j l h; rfl
  · simp only [tSum, ← Fin.sum_univ_def]

private theorem all_counts :
    tSum T0 = 260 ∧ tSum T1 = 472 ∧ tSum T2 = 784 ∧ tSum T3 = 1196 ∧ tSum T4 = 1712 ∧
    tSum T5 = 2340 ∧ tSum T6 = 3088 ∧ tSum T7 = 3964 ∧ tSum T8 = 4976 := by decide +kernel

private theorem recurrence (n : ℕ) (hn : 6 < n) :
    (a n : ℚ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) := by
  have tv (k : Fin 9) (c : ℤ) (hc : tSum (T k.castSucc) = c) : a (k.val + 1) = c := by
    have := (init_val k.castSucc).trans hc; exact_mod_cast this
  have h3 : (a 3 : ℚ) = 784 := by exact_mod_cast (init_val 2).trans all_counts.2.2.1
  have h4 : (a 4 : ℚ) = 1196 := by exact_mod_cast (init_val 3).trans all_counts.2.2.2.1
  have h5 : (a 5 : ℚ) = 1712 := by exact_mod_cast (init_val 4).trans all_counts.2.2.2.2.1
  have h6 : (a 6 : ℚ) = 2340 := by exact_mod_cast (init_val 5).trans all_counts.2.2.2.2.2.1
  have h7 : (a 7 : ℚ) = 3088 := by exact_mod_cast (init_val 6).trans all_counts.2.2.2.2.2.2.1
  have h8 : (a 8 : ℚ) = 3964 := by exact_mod_cast (init_val 7).trans all_counts.2.2.2.2.2.2.2.1
  have h9 : (a 9 : ℚ) = 4976 := by exact_mod_cast (init_val 8).trans all_counts.2.2.2.2.2.2.2.2
  by_cases hs : n ≤ 9
  · interval_cases n <;> norm_num [h3, h4, h5, h6, h7, h8, h9]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
  have h : total (v (m + 9)) = 4 * total (v (m + 8)) - 6 * total (v (m + 7)) + 4 * total (v (m + 6)) - total (v (m + 5)) := by
    simp only [total_eq]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by split_ifs with ht; exact differences m t.1 t.2.1 t.2.2 ht; ring
  simp only [show m + 10 - 1 = m + 8 + 1 by omega, show m + 10 - 2 = m + 7 + 1 by omega, show m + 10 - 3 = m + 6 + 1 by omega,
    show m + 10 - 4 = m + 5 + 1 by omega, show m + 10 = m + 9 + 1 by omega]
  have hz : (a (m + 9 + 1) : ℤ) = 4 * (a (m + 8 + 1) : ℤ) - 6 * (a (m + 7 + 1) : ℤ) + 4 * (a (m + 6 + 1) : ℤ) - (a (m + 5 + 1) : ℤ) := by
    rw [value (m + 9), value (m + 8), value (m + 7), value (m + 6), value (m + 5)]; exact h
  exact_mod_cast hz

private theorem generating :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * ((1 - X) ^ 4) =
      4 * X * (65 - 142 * X + 114 * X ^ 2 - 37 * X ^ 3 + X ^ 4 + X ^ 5) := by
  let S := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  have lhs : S * ((1 - X) ^ 4) = S - (4 : ℕ) • (S * X ^ 1) + (6 : ℕ) • (S * X ^ 2) - (4 : ℕ) • (S * X ^ 3) + S * X ^ 4 := by simp only [nsmul_eq_mul]; ring
  have rhs : (4 * X * (65 - 142 * X + 114 * X ^ 2 - 37 * X ^ 3 + X ^ 4 + X ^ 5) : PowerSeries ℚ) =
      (260 : ℕ) • X ^ 1 - (568 : ℕ) • X ^ 2 + (456 : ℕ) • X ^ 3 - (148 : ℕ) • X ^ 4 + (4 : ℕ) • X ^ 5 + (4 : ℕ) • X ^ 6 := by simp only [nsmul_eq_mul]; ring
  change S * _ = _; rw [lhs, rhs]; ext n
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, S, coeff_mk]
  by_cases h : 7 ≤ n
  · have recn := recurrence n h
    simp only [nsmul_eq_mul, if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega),
      if_neg (show n ≠ 0 by omega), if_neg (show n - 1 ≠ 0 by omega), if_neg (show n - 2 ≠ 0 by omega), if_neg (show n - 3 ≠ 0 by omega), if_neg (show n - 4 ≠ 0 by omega),
      if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 5 by omega), if_neg (show n ≠ 6 by omega)]
    norm_num; linarith
  · have h1 : a 1 = 260 := by exact_mod_cast (init_val 0).trans all_counts.1
    have h2 : a 2 = 472 := by exact_mod_cast (init_val 1).trans all_counts.2.1
    have h3 : a 3 = 784 := by exact_mod_cast (init_val 2).trans all_counts.2.2.1
    have h4 : a 4 = 1196 := by exact_mod_cast (init_val 3).trans all_counts.2.2.2.1
    have h5 : a 5 = 1712 := by exact_mod_cast (init_val 4).trans all_counts.2.2.2.2.1
    have h6 : a 6 = 2340 := by exact_mod_cast (init_val 5).trans all_counts.2.2.2.2.2.1
    interval_cases n <;> simp [h1, h2, h3, h4, h5, h6] <;> norm_num

end

theorem OMA.solution : type_of% @OMA.S_oeis_a253504.main := ⟨generating, recurrence⟩
