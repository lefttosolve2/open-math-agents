import OMAStatements.S_oeis_a282715
import Mathlib

namespace OMA.A282715Proof

open OMA.S_oeis_a282715

private abbrev Vec := ℤ × ℤ × ℤ

private def vsum (v : Vec) : ℤ := v.1 + v.2.1 + v.2.2

private def step (d : ℕ) (v : Vec) : Vec :=
  match d with
  | 0 => (vsum v, v.2.1, v.2.2)
  | 1 => (v.1, vsum v, v.2.2)
  | _ => (v.1, v.2.1, vsum v)

private def eval : List ℕ → Vec → Vec
  | [], v => v
  | d :: w, v => step d (eval w v)

private def V (w : List ℕ) : Vec := eval w (1, 0, 0)

private lemma eval_append (w₁ w₂ : List ℕ) (v : Vec) :
    eval (w₁ ++ w₂) v = eval w₁ (eval w₂ v) := by
  induction w₁ with
  | nil => rfl
  | cons d w ih => simp [eval, ih]

private lemma step_add (d : ℕ) (u v : Vec) :
    step d (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2) =
      ((step d u).1 + (step d v).1, (step d u).2.1 + (step d v).2.1,
       (step d u).2.2 + (step d v).2.2) := by
  cases d with
  | zero => simp [step, vsum]; ring
  | succ d =>
    cases d with
    | zero => simp [step, vsum]; ring
    | succ d => simp [step, vsum]; ring

private lemma step_sub (d : ℕ) (u v : Vec) :
    step d (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2) =
      ((step d u).1 - (step d v).1, (step d u).2.1 - (step d v).2.1,
       (step d u).2.2 - (step d v).2.2) := by
  cases d with
  | zero => simp [step, vsum]; ring
  | succ d =>
    cases d with
    | zero => simp [step, vsum]; ring
    | succ d => simp [step, vsum]; ring

private lemma step_smul (d : ℕ) (c : ℤ) (v : Vec) :
    step d (c * v.1, c * v.2.1, c * v.2.2) =
      (c * (step d v).1, c * (step d v).2.1, c * (step d v).2.2) := by
  cases d with
  | zero => simp [step, vsum]; ring
  | succ d =>
    cases d with
    | zero => simp [step, vsum]; ring
    | succ d => simp [step, vsum]; ring

private lemma eval_add (w : List ℕ) (u v : Vec) :
    eval w (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2) =
      ((eval w u).1 + (eval w v).1, (eval w u).2.1 + (eval w v).2.1,
       (eval w u).2.2 + (eval w v).2.2) := by
  induction w with
  | nil => rfl
  | cons d w ih => simp only [eval, ih, step_add]

private lemma eval_sub (w : List ℕ) (u v : Vec) :
    eval w (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2) =
      ((eval w u).1 - (eval w v).1, (eval w u).2.1 - (eval w v).2.1,
       (eval w u).2.2 - (eval w v).2.2) := by
  induction w with
  | nil => rfl
  | cons d w ih => simp only [eval, ih, step_sub]

private lemma eval_smul (w : List ℕ) (c : ℤ) (v : Vec) :
    eval w (c * v.1, c * v.2.1, c * v.2.2) =
      (c * (eval w v).1, c * (eval w v).2.1, c * (eval w v).2.2) := by
  induction w with
  | nil => rfl
  | cons d w ih => simp only [eval, ih, step_smul]

private def swap (v : Vec) : Vec := (v.2.2, v.2.1, v.1)

private lemma swap_step {d : ℕ} (hd : d < 3) (v : Vec) :
    swap (step d v) = step (2 - d) (swap v) := by
  interval_cases d <;> simp [swap, step, vsum] <;> ring_nf

private lemma swap_eval (w : List ℕ) (hw : ∀ d ∈ w, d < 3) (v : Vec) :
    swap (eval w v) = eval (w.map (2 - ·)) (swap v) := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    simp only [List.map_cons, eval]
    rw [swap_step (hw d List.mem_cons_self),
        ih (fun x hx => hw x (List.mem_cons_of_mem d hx))]

private lemma vsum_swap (v : Vec) : vsum (swap v) = vsum v := by
  simp [vsum, swap]; ring

private lemma mem_support_iff (w : List ℕ) (x : ℕ) :
    x ∈ support w ↔ ∃ u, List.Sublist u w ∧ Nat.ofDigits 3 u = x := by
  simp [support, List.mem_sublists']

private lemma support_cons (d : ℕ) (w : List ℕ) :
    support (d :: w) = support w ∪ (support w).image (fun x => d + 3 * x) := by
  ext x
  simp only [mem_support_iff, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    cases hu with
    | cons _ h => exact Or.inl ⟨u, h, rfl⟩
    | cons_cons _ h =>
      refine Or.inr ⟨Nat.ofDigits 3 _, ⟨_, h, rfl⟩, ?_⟩
      simp [Nat.ofDigits]
  · rintro (⟨u, hu, rfl⟩ | ⟨y, ⟨u, hu, rfl⟩, rfl⟩)
    · exact ⟨u, List.Sublist.cons d hu, rfl⟩
    · exact ⟨d :: u, List.Sublist.cons_cons d hu, by simp [Nat.ofDigits]⟩

private lemma zero_mem_support (w : List ℕ) : 0 ∈ support w := by
  rw [mem_support_iff]
  exact ⟨[], List.nil_sublist w, rfl⟩

private def B (r : ℕ) (w : List ℕ) : Finset ℕ := (support w).filter (fun x => x % 3 = r)

private lemma B_subset_image {d : ℕ} (hd : d < 3) (w : List ℕ) (hw : ∀ a ∈ w, a < 3) :
    B d w ⊆ (support w).image (fun x => d + 3 * x) := by
  intro x hx
  simp only [B, Finset.mem_filter, mem_support_iff] at hx
  rcases hx with ⟨⟨u, hu, rfl⟩, hmod⟩
  rw [Finset.mem_image]
  cases u with
  | nil =>
    simp only [Nat.ofDigits] at hmod
    have hd0 : d = 0 := by omega
    subst hd0
    exact ⟨0, zero_mem_support w, by simp [Nat.ofDigits]⟩
  | cons a t =>
    have ha : a < 3 := hw a (hu.subset List.mem_cons_self)
    simp only [Nat.ofDigits, Nat.cast_id] at hmod
    have had : a = d := by omega
    subst had
    exact ⟨Nat.ofDigits 3 t,
      (mem_support_iff w _).mpr ⟨t, (List.sublist_cons_self a t).trans hu, rfl⟩,
      by simp [Nat.ofDigits]⟩

private lemma B_cons_eq {d : ℕ} (hd : d < 3) (w : List ℕ) (hw : ∀ a ∈ w, a < 3) :
    B d (d :: w) = (support w).image (fun x => d + 3 * x) := by
  ext x
  simp only [B, support_cons, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hx | ⟨y, hy, rfl⟩, hmod⟩
    · have := B_subset_image hd w hw (Finset.mem_filter.mpr ⟨hx, hmod⟩)
      simpa [Finset.mem_image] using this
    · exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Or.inr ⟨y, hy, rfl⟩, by omega⟩

private lemma B_cons_ne {d r : ℕ} (hd : d < 3) (hr : r < 3) (hne : r ≠ d) (w : List ℕ) :
    B r (d :: w) = B r w := by
  ext x
  simp only [B, support_cons, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hx | ⟨y, _, rfl⟩, hmod⟩
    · exact ⟨hx, hmod⟩
    · omega
  · rintro ⟨hx, hmod⟩
    exact ⟨Or.inl hx, hmod⟩

private lemma card_support_eq_sum_B (w : List ℕ) :
    (support w).card = (B 0 w).card + (B 1 w).card + (B 2 w).card := by
  have hdisj01 : Disjoint (B 0 w) (B 1 w) := by
    rw [Finset.disjoint_left]; intro x h0 h1; simp [B] at h0 h1; omega
  have hdisj012 : Disjoint (B 0 w ∪ B 1 w) (B 2 w) := by
    rw [Finset.disjoint_left]; intro x h01 h2; simp [B] at h01 h2; omega
  have hunion : support w = (B 0 w ∪ B 1 w) ∪ B 2 w := by
    ext x; simp only [B, Finset.mem_union, Finset.mem_filter]; constructor
    · intro hx; have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases this with h | h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inl (Or.inr ⟨hx, h⟩)
      · exact Or.inr ⟨hx, h⟩
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  rw [hunion, Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01]

private lemma card_B_eq_V (w : List ℕ) (hw : ∀ d ∈ w, d < 3) :
    (((B 0 w).card : ℤ), ((B 1 w).card : ℤ), ((B 2 w).card : ℤ)) = V w := by
  induction w with
  | nil =>
    have h0 : B 0 [] = {0} := by decide
    have h1 : B 1 [] = ∅ := by decide
    have h2 : B 2 [] = ∅ := by decide
    simp [h0, h1, h2, V, eval]
  | cons d w ih =>
    have hd : d < 3 := hw d List.mem_cons_self
    have hw' : ∀ a ∈ w, a < 3 := fun a ha => hw a (List.mem_cons_of_mem d ha)
    have ih' := ih hw'
    have h0 : ((B 0 w).card : ℤ) = (V w).1 := congrArg Prod.fst ih'
    have h1 : ((B 1 w).card : ℤ) = (V w).2.1 := congrArg (fun p => p.2.1) ih'
    have h2 : ((B 2 w).card : ℤ) = (V w).2.2 := congrArg (fun p => p.2.2) ih'
    have hinj : Function.Injective (fun x : ℕ => d + 3 * x) := fun x y h => by
      dsimp only at h; omega
    have hcard : (((support w).image (fun x => d + 3 * x)).card : ℤ) = vsum (V w) := by
      rw [Finset.card_image_of_injective _ hinj, card_support_eq_sum_B]
      push_cast
      rw [h0, h1, h2, vsum]
    have hV : V (d :: w) = step d (V w) := rfl
    rw [hV]
    interval_cases d
    · rw [B_cons_eq (by omega) w hw', B_cons_ne (by omega) (by omega) (by omega) w,
          B_cons_ne (by omega) (by omega) (by omega) w, hcard, h1, h2]
      rfl
    · rw [B_cons_ne (by omega) (by omega) (by omega) w, B_cons_eq (by omega) w hw',
          B_cons_ne (by omega) (by omega) (by omega) w, h0, hcard, h2]
      rfl
    · rw [B_cons_ne (by omega) (by omega) (by omega) w,
          B_cons_ne (by omega) (by omega) (by omega) w, B_cons_eq (by omega) w hw',
          h0, h1, hcard]
      rfl

private lemma S_eq_vsum (n : ℕ) : S n = vsum (V (Nat.digits 3 n)) := by
  have hw : ∀ d ∈ Nat.digits 3 n, d < 3 := fun d hd => Nat.digits_lt_base (by omega) hd
  have h := card_B_eq_V (Nat.digits 3 n) hw
  have h0 : ((B 0 (Nat.digits 3 n)).card : ℤ) = (V (Nat.digits 3 n)).1 := congrArg Prod.fst h
  have h1 : ((B 1 (Nat.digits 3 n)).card : ℤ) = (V (Nat.digits 3 n)).2.1 :=
    congrArg (fun p => p.2.1) h
  have h2 : ((B 2 (Nat.digits 3 n)).card : ℤ) = (V (Nat.digits 3 n)).2.2 :=
    congrArg (fun p => p.2.2) h
  rw [S, card_support_eq_sum_B]
  push_cast
  rw [h0, h1, h2, vsum]

private lemma V_mul3_add (n d : ℕ) (hd : d < 3) :
    V (Nat.digits 3 (3 * n + d)) = step d (V (Nat.digits 3 n)) := by
  by_cases h0 : n = 0 ∧ d = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp [V, eval, step, vsum]
  · have hpos : 0 < 3 * n + d := by omega
    have hdig : Nat.digits 3 (3 * n + d) = d :: Nat.digits 3 n := by
      rw [Nat.digits_def' (by omega) hpos]
      have hmod : (3 * n + d) % 3 = d := by omega
      have hdiv : (3 * n + d) / 3 = n := by omega
      rw [hmod, hdiv]
    rw [hdig]; rfl

private lemma S_mul3_add (n d : ℕ) (hd : d < 3) :
    S (3 * n + d) = vsum (step d (V (Nat.digits 3 n))) := by
  rw [S_eq_vsum, V_mul3_add n d hd]

private lemma S_mul9_add (n q r : ℕ) (hq : q < 3) (hr : r < 3) :
    S (9 * n + (3 * q + r)) = vsum (step r (step q (V (Nat.digits 3 n)))) := by
  have heq : 9 * n + (3 * q + r) = 3 * (3 * n + q) + r := by omega
  rw [heq, S_eq_vsum, V_mul3_add (3 * n + q) r hr, V_mul3_add n q hq]

private def pad3 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, r => (r % 3) :: pad3 k (r / 3)

private lemma pad3_lt (k r : ℕ) : ∀ d ∈ pad3 k r, d < 3 := by
  induction k generalizing r with
  | zero => simp [pad3]
  | succ k ih =>
    intro d hd
    simp only [pad3, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact Nat.mod_lt r (by omega)
    · exact ih (r / 3) d hd

private lemma V_pad_append (k r a : ℕ) (hr : r < 3 ^ k) :
    V (Nat.digits 3 (a * 3 ^ k + r)) = eval (pad3 k r) (V (Nat.digits 3 a)) := by
  induction k generalizing r with
  | zero =>
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0
    simp [pad3, eval]
  | succ k ih =>
    have hdiv : r / 3 < 3 ^ k := by
      rw [pow_succ'] at hr; omega
    have heq : a * 3 ^ (k + 1) + r = 3 * (a * 3 ^ k + r / 3) + r % 3 := by
      have hdm := Nat.div_add_mod r 3
      rw [pow_succ']
      linarith
    rw [heq, V_mul3_add _ (r % 3) (Nat.mod_lt r (by omega)), ih (r / 3) hdiv]
    rfl

private lemma pad3_comp (k r : ℕ) (hr : r < 3 ^ k) :
    pad3 k (3 ^ k - 1 - r) = (pad3 k r).map (2 - ·) := by
  induction k generalizing r with
  | zero => simp [pad3]
  | succ k ih =>
    have hr' : r / 3 < 3 ^ k := by rw [pow_succ'] at hr; omega
    have h1 : 3 ^ (k + 1) - 1 - r = 3 * (3 ^ k - 1 - r / 3) + (2 - r % 3) := by
      have hpow : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
      rw [pow_succ'] at hr ⊢
      omega
    have hmod : (3 ^ (k + 1) - 1 - r) % 3 = 2 - r % 3 := by
      rw [h1]; omega
    have hdiv : (3 ^ (k + 1) - 1 - r) / 3 = 3 ^ k - 1 - r / 3 := by
      rw [h1]; omega
    simp only [pad3, List.map_cons, hmod, hdiv, ih (r / 3) hr']

private lemma V0 : V (Nat.digits 3 0) = (1, 0, 0) := by decide
private lemma V1 : V (Nat.digits 3 1) = (1, 1, 0) := by decide
private lemma V2 : V (Nat.digits 3 2) = (1, 0, 1) := by decide
private lemma V3 : V (Nat.digits 3 3) = (2, 1, 0) := by decide
private lemma V4 : V (Nat.digits 3 4) = (1, 2, 0) := by decide
private lemma V5 : V (Nat.digits 3 5) = (1, 1, 2) := by decide
private lemma V6 : V (Nat.digits 3 6) = (2, 0, 1) := by decide
private lemma V7 : V (Nat.digits 3 7) = (1, 2, 1) := by decide
private lemma V8 : V (Nat.digits 3 8) = (1, 0, 2) := by decide

theorem main_proof : type_of% @OMA.S_oeis_a282715.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [S_eq_vsum, V0]; rfl
    · rw [S_eq_vsum, V1]; rfl
    · rw [S_eq_vsum, V2]; rfl
  · intro n
    have h0 := S_mul3_add n 0 (by omega)
    have h1 := S_mul3_add n 1 (by omega)
    have h2 := S_mul3_add n 2 (by omega)
    have h90 := S_mul9_add n 0 0 (by omega) (by omega)
    have h91 := S_mul9_add n 0 1 (by omega) (by omega)
    have h93 := S_mul9_add n 1 0 (by omega) (by omega)
    have h94 := S_mul9_add n 1 1 (by omega) (by omega)
    have h96 := S_mul9_add n 2 0 (by omega) (by omega)
    have h97 := S_mul9_add n 2 1 (by omega) (by omega)
    have hn := S_eq_vsum n
    simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.add_zero] at h0 h90 h91 h93 h94
    have h96' : S (9 * n + 6) = vsum (step 0 (step 2 (V (Nat.digits 3 n)))) := h96
    have h97' : S (9 * n + 7) = vsum (step 1 (step 2 (V (Nat.digits 3 n)))) := h97
    have h93' : S (9 * n + 3) = vsum (step 0 (step 1 (V (Nat.digits 3 n)))) := h93
    have h94' : S (9 * n + 4) = vsum (step 1 (step 1 (V (Nat.digits 3 n)))) := h94
    simp only [step, vsum] at hn h0 h1 h2 h90 h91 h93' h94' h96' h97'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro k r hr
    have hS : ∀ a, S (a * 3 ^ k + r) = vsum (eval (pad3 k r) (V (Nat.digits 3 a))) := fun a => by
      rw [S_eq_vsum, V_pad_append k r a hr]
    have h0 : S r = vsum (eval (pad3 k r) (1, 0, 0)) := by
      have := hS 0; rw [V0, zero_mul, zero_add] at this; exact this
    have h1 : S (3 ^ k + r) = vsum (eval (pad3 k r) (1, 1, 0)) := by
      have := hS 1; rw [V1, one_mul] at this; exact this
    have h2 : S (2 * 3 ^ k + r) = vsum (eval (pad3 k r) (1, 0, 1)) := by
      have := hS 2; rw [V2] at this; exact this
    have h3 : S (3 * 3 ^ k + r) = vsum (eval (pad3 k r) (2, 1, 0)) := by
      have := hS 3; rw [V3] at this; exact this
    have h4 : S (4 * 3 ^ k + r) = vsum (eval (pad3 k r) (1, 2, 0)) := by
      have := hS 4; rw [V4] at this; exact this
    have h5 : S (5 * 3 ^ k + r) = vsum (eval (pad3 k r) (1, 1, 2)) := by
      have := hS 5; rw [V5] at this; exact this
    have h6 : S (6 * 3 ^ k + r) = vsum (eval (pad3 k r) (2, 0, 1)) := by
      have := hS 6; rw [V6] at this; exact this
    have h7 : S (7 * 3 ^ k + r) = vsum (eval (pad3 k r) (1, 2, 1)) := by
      have := hS 7; rw [V7] at this; exact this
    have h8 : S (8 * 3 ^ k + r) = vsum (eval (pad3 k r) (1, 0, 2)) := by
      have := hS 8; rw [V8] at this; exact this
    set w := pad3 k r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h3, h1, h0]
      have he := eval_add w (1, 1, 0) (1, 0, 0)
      norm_num at he; rw [he]; simp [vsum]; ring
    · rw [h4, h1, h0]
      have hs := eval_smul w 2 (1, 1, 0)
      have he := eval_sub w (2, 2, 0) (1, 0, 0)
      norm_num at hs he; rw [he, hs]; simp [vsum]; ring
    · rw [h5, h1, h2, h0]
      have hs2 := eval_smul w 2 (1, 0, 1)
      have hs0 := eval_smul w 2 (1, 0, 0)
      have ha := eval_add w (1, 1, 0) (2, 0, 2)
      have he := eval_sub w (3, 1, 2) (2, 0, 0)
      norm_num at hs2 hs0 ha he; rw [he, ha, hs2, hs0]; simp [vsum]; ring
    · rw [h6, h2, h0]
      have he := eval_add w (1, 0, 1) (1, 0, 0)
      norm_num at he; rw [he]; simp [vsum]; ring
    · rw [h7, h2, h1, h0]
      have hs1 := eval_smul w 2 (1, 1, 0)
      have hs0 := eval_smul w 2 (1, 0, 0)
      have ha := eval_add w (1, 0, 1) (2, 2, 0)
      have he := eval_sub w (3, 2, 1) (2, 0, 0)
      norm_num at hs1 hs0 ha he; rw [he, ha, hs1, hs0]; simp [vsum]; ring
    · rw [h8, h2, h0]
      have hs := eval_smul w 2 (1, 0, 1)
      have he := eval_sub w (2, 0, 2) (1, 0, 0)
      norm_num at hs he; rw [he, hs]; simp [vsum]; ring
  · intro k r hr
    have hr' : 3 ^ k - 1 - r < 3 ^ k := by
      have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega); omega
    rw [S_eq_vsum, S_eq_vsum, V_pad_append k r 2 hr, V_pad_append k (3 ^ k - 1 - r) 2 hr',
        pad3_comp k r hr, V2]
    have hsw : swap (1, 0, 1) = (1, 0, 1) := rfl
    have he := swap_eval (pad3 k r) (pad3_lt k r) (1, 0, 1)
    rw [hsw] at he
    rw [← he, vsum_swap]

end OMA.A282715Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a282715.main :=
  OMA.A282715Proof.main_proof
